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

* `mellin_eq_stieltjesRemainder_of_lt_one`: the ordinary moment of a Stieltjes remainder
  equals the corresponding value of the continued Mellin transform.
* `hasMellin_stieltjesLogRemainder`: the finite part at an integral Mellin pole is the ordinary
  moment of a remainder formed by splitting the positive ray at one.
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
private lemma hasMellin_cpow_Ioi_one (c : ℂ) {s : ℂ} (hs : (s + c).re < 0) :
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
private lemma hasMellin_const_mul {g : ℝ → ℂ} {a m s : ℂ} (h : a ≠ 0 → HasMellin g s m) :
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
  have hv₀ : v - ((r / 2 : ℝ) : ℂ) ∈ V := hball (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith)
  have hv₁ : v + ((r / 2 : ℝ) : ℂ) ∈ V := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith)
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
    · refine mellinConvergent_indicator_mono measurableSet_Ioc (hlowV _ hv₀).1 fun t ht ht0 => ?_
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      refine Real.rpow_le_one ht0.le ht.2 ?_
      simp only [Complex.sub_re, Complex.ofReal_re]
      linarith
    · have hs' : 1 - n - α < s.re := by
        exact (min_lt_iff.1 hs).resolve_right fun h' => h h'.le
      have hI := ((integrable_indicator_iff measurableSet_Ioc).2 hflint).locallyIntegrable
      refine mellinConvergent_of_isBigO_rpow (a := s.re + 1) (b := 1 - n - α)
        (hI.locallyIntegrableOn _) ?_ (by linarith) ?_ hs'
      · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
        filter_upwards [eventually_gt_atTop 1] with t ht
        exact (indicator_of_notMem (s := Set.Ioc 0 1)
          (fun h : t ∈ Set.Ioc (0 : ℝ) 1 => (not_le.2 ht) h.2) fn).symm
      · refine (hfn.congr' ?_ ?_)
        · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
          exact (indicator_of_mem (s := Set.Ioc 0 1)
            (show t ∈ Set.Ioc (0 : ℝ) 1 from ⟨ht.1, ht.2.le⟩) fn).symm
        · exact Eventually.of_forall fun t => by ring_nf
  have hHconv : ∀ s : ℂ, s.re ≤ σ → MellinConvergent fh s := by
    intro s hs
    by_cases h : s.re ≤ v.re + r / 2
    · refine mellinConvergent_indicator_mono measurableSet_Ioi
        (mellinConvergent_indicator measurableSet_Ioi (hMV _ hv₁).1) fun t ht ht0 => ?_
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      refine Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt ht) ?_
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
      linarith
    · have hs' : s.re ≤ z.re := by
        exact (le_max_iff.1 hs).resolve_left h
      refine mellinConvergent_indicator_mono measurableSet_Ioi hhigh.1 fun t ht ht0 => ?_
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      refine Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt ht) ?_
      simp only [Complex.sub_re]
      linarith
  have hGd : DifferentiableOn ℂ (mellin fl) {s : ℂ | ρ < s.re ∧ s.re < σ + 1} :=
    DLMF.AlgebraicAnalytic.differentiableOn_mellin fun s h1 _ => hGconv s (by simpa using h1)
  have hHd : DifferentiableOn ℂ (mellin fh) {s : ℂ | ρ - 1 < s.re ∧ s.re < σ} :=
    DLMF.AlgebraicAnalytic.differentiableOn_mellin fun s _ h2 => hHconv s (by simpa using h2.le)
  have hHc : ContinuousOn (mellin fh) {s : ℂ | s.re ≤ σ} := by
    refine continuousOn_of_dominated (μ := volume.restrict (Set.Ioi 0))
      (F := fun s (t : ℝ) => (t : ℂ) ^ (s - 1) • fh t)
      (bound := fun t : ℝ => ‖(t : ℂ) ^ ((σ : ℂ) - 1) • fh t‖)
      (fun s hs => (hHconv s hs).aestronglyMeasurable) (fun s hs => ?_)
      (hHconv σ (by simp)).norm ?_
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
      · rw [show fh t = 0 from indicator_of_notMem h1 _]
        simp
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt ht)
      exact (((continuous_id.sub continuous_const).const_cpow (Or.inl ht0)).smul
        continuous_const).continuousOn
  -- clearing the poles
  set P : ℂ → ℂ := fun w => ∏ j ∈ range n, (w + c j)
  set Q : ℂ → ℂ := fun w => ∑ k ∈ range n, a k * ∏ j ∈ (range n).erase k, (w + c j)
  set D : Set ℂ := U ∩ {w : ℂ | ρ < w.re ∧ w.re < σ}
  have hDo : IsOpen D := hUo.inter ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const))
  have hPd : Differentiable ℂ P := by fun_prop
  have hQd : Differentiable ℂ Q := by fun_prop
  have hEq : EqOn (fun w => P w * M w) (fun w => P w * (mellin fl w + mellin fh w) + Q w) D := by
    have hA1 : AnalyticOnNhd ℂ (fun w => P w * M w) D :=
      (hPd.differentiableOn.mul (hMd.mono inter_subset_left)).analyticOnNhd hDo
    have hA2 : AnalyticOnNhd ℂ (fun w => P w * (mellin fl w + mellin fh w) + Q w) D := by
      refine DifferentiableOn.analyticOnNhd ?_ hDo
      refine (hPd.differentiableOn.mul ((hGd.mono ?_).add (hHd.mono ?_))).add hQd.differentiableOn
      · intro w hw; exact ⟨hw.2.1, by linarith [hw.2.2]⟩
      · intro w hw; exact ⟨by linarith [hw.2.1], hw.2.2⟩
    have hconvD : Convex ℝ D :=
      hUc.inter ((convex_halfSpace_re_gt ρ).inter (convex_halfSpace_re_lt σ))
    have hvD : v ∈ D := ⟨hVU hv, hvρ, hvσ⟩
    refine hA1.eqOn_of_preconnected_of_frequently_eq hA2 hconvD.isPreconnected hvD ?_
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
    rw [(hlowV w hwV).2, mul_add, prod_mul_sum_div_eq hwP]
  -- passing to the limit at `z`
  have hPz : P z ≠ 0 := by
    refine prod_ne_zero_iff.2 fun j hj h => ?_
    have := congrArg Complex.re h
    have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.1 hj
    simp only [hcdef, Complex.add_re, Complex.sub_re, Complex.natCast_re, Complex.ofReal_re,
      Complex.one_re, Complex.zero_re] at this
    linarith
  have hzP : ∀ j ∈ range n, z + c j ≠ 0 := fun j hj h => hPz (prod_eq_zero hj h)
  have hlim : P z * M z = P z * (mellin fl z + mellin fh z) + Q z := by
    set g : ℝ → ℂ := fun ε => z + ε • (v - z) with hg
    have hgt : Tendsto g (𝓝[>] 0) (𝓝 z) := by
      have : Continuous g := by fun_prop
      simpa [hg] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have hgD : ∀ᶠ ε in 𝓝[>] (0 : ℝ), g ε ∈ D := by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
      refine ⟨hUc.add_smul_sub_mem hz (hVU hv) ⟨hε.1.le, hε.2.le⟩, ?_⟩
      have hre : (g ε).re = z.re + ε * (v.re - z.re) := by simp [hg]
      show ρ < (g ε).re ∧ (g ε).re < σ
      rw [hre]
      constructor <;> nlinarith [hε.1, hε.2]
    have hM' : Tendsto (fun ε => P (g ε) * M (g ε)) (𝓝[>] 0) (𝓝 (P z * M z)) :=
      ((hPd z).continuousAt.mul
        (hMd.differentiableAt (hUo.mem_nhds hz)).continuousAt).tendsto.comp hgt
    have hzG : z ∈ {s : ℂ | ρ < s.re ∧ s.re < σ + 1} :=
      ⟨hzρ, by linarith⟩
    have hGz : ContinuousAt (mellin fl) z :=
      (hGd.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const) |>.mem_nhds hzG)).continuousAt
    have hgH : Tendsto g (𝓝[>] 0) (𝓝[{s : ℂ | s.re ≤ σ}] z) :=
      tendsto_nhdsWithin_iff.2 ⟨hgt, hgD.mono fun ε hε => hε.2.2.le⟩
    have hΦ : Tendsto (fun ε => P (g ε) * (mellin fl (g ε) + mellin fh (g ε)) + Q (g ε))
        (𝓝[>] 0) (𝓝 (P z * (mellin fl z + mellin fh z) + Q z)) :=
      (((hPd z).continuousAt.tendsto.comp hgt).mul ((hGz.tendsto.comp hgt).add
        ((hHc z hzσ).tendsto.comp hgH))).add ((hQd z).continuousAt.tendsto.comp hgt)
    refine tendsto_nhds_unique hM' (hΦ.congr' ?_)
    filter_upwards [hgD] with ε hε
    exact (hEq hε).symm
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
private lemma mellinConvergent_comp_inv_iff {f : ℝ → ℂ} {z : ℂ} :
    MellinConvergent (fun t => f t⁻¹) z ↔ MellinConvergent f (-z) := by
  simpa only [Real.rpow_neg_one, ofReal_neg, ofReal_one, div_neg, div_one] using
    MellinConvergent.comp_rpow (f := f) (s := z) (a := -1) (by norm_num)

/-- Agreement on the positive axis preserves the Mellin transform. -/
private lemma hasMellin_congr_positive {f g : ℝ → ℂ} {s m : ℂ}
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
private lemma locallyIntegrableOn_positive_of_integrableOn_Ioc {f : ℝ → ℂ}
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
  change x ^ a * t ^ a = (x * t) ^ a
  rw [Real.mul_rpow hx.le ht]

/-- DLMF 2.6.62: for `α ≠ β`, under 2.6.55–2.6.56 with continued Mellin transforms `Mh` of
`h` and `Mf` of `f`, the identity uses the values at `j + α` and `1 - k - β`, respectively.
Each evaluation point lies in its own convex continuation domain, so poles between evaluation
points are allowed.
`I(x) = ∑_{j<n} a_j 𝓜h(j+α) x^{-j-α} + ∑_{k<n} b_k 𝓜f(1-k-β) x^{-k-β} + δ_n(x)`
for `x > 0`, with `δ_n(x) = ∫₀^∞ f_n(t) h_n(xt) dt`. Here `f` is locally integrable and `h`
continuous on `(0, ∞)`, with `h(t) = O(t^{-c})` as `t → 0+` for some `c < α` and
`f(t) = O(t^{-ρ})` as `t → ∞` for some `ρ > 1 - β`; local integrability of both `f` and `h`
does not make `t ↦ f(t) h(xt)` locally integrable. -/
@[dlmf 2.6.E62]
theorem mellinConvolutionIntegral_eq {f h : ℝ → ℂ} {a b : ℕ → ℂ} {α β : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hαβ : α ≠ β) {n : ℕ} (hn : 1 ≤ n)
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
  let G (t : ℝ) := h t⁻¹
  let Q (m : ℕ) (t : ℝ) :=
    G t - ∑ j ∈ range m, b j * ((t ^ ((j : ℝ) + (β + 1) - 1) : ℝ) : ℂ)
  have heInv (t : ℝ) (ht : 0 < t) (j : ℕ) :
      (t⁻¹) ^ (-(j : ℝ) - β) = t ^ ((j : ℝ) + (β + 1) - 1) := by
    rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
    congr 1
    ring
  have hQ (m : ℕ) (hm : m ≤ n) :
      Q m =O[𝓝[>] 0] fun t => t ^ ((m : ℝ) + (β + 1) - 1) := by
    apply sub_sum_range_rpow_isBigO_of_le hm
    refine (hhn.comp_tendsto tendsto_inv_nhdsGT_zero).congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [Function.comp_apply, G]
      congr 1
      exact sum_congr rfl fun j _ => by rw [heInv t ht j]
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact heInv t ht n
  have hGzero : G =O[𝓝[>] 0] fun t => t ^ β := by simpa [Q] using hQ 0 ((Nat.zero_le 1).trans hn)
  have hhTop : h =O[atTop] fun t => t ^ (-β) := by
    refine (hGzero.comp_tendsto tendsto_inv_atTop_nhdsGT_zero).congr' ?_ ?_
    · exact Eventually.of_forall fun t => by simp [G]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [Function.comp_apply, Real.inv_rpow ht.le, Real.rpow_neg ht.le]
  have hGtop : G =O[atTop] fun t => t ^ (-(-c)) := by
    refine (hh0.comp_tendsto tendsto_inv_atTop_nhdsGT_zero).congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Function.comp_apply, Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv, neg_neg]
  have hGLoc (R : ℝ) (_hR : 0 < R) : IntegrableOn G (Ioc 0 R) :=
    integrableOn_Ioc_inv_comp_of_isBigO_atTop hhcont (by linarith) hhTop R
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
    let m := j + (1 - e)
    have hj' := Finset.mem_range.mp hj
    obtain ⟨U, hUc, hz, hM⟩ := hMh j hj'
    have hstrip : 1 - (m : ℝ) - (β + 1) < (-((j : ℂ) + α)).re ∧
        (-((j : ℂ) + α)).re < 2 - (m : ℝ) - (β + 1) := by
      rcases lt_or_gt_of_ne hαβ with h | h
      · simp [m, e, h]; constructor <;> linarith
      · simp [m, e, not_lt_of_gt h]; constructor <;> linarith
    have hm : m ≤ n := by dsimp [m]; omega
    let N : ℂ →ₗ[ℝ] ℂ := -LinearMap.id
    have hU' : Convex ℝ ((fun w : ℂ => -w) ⁻¹' U) := hUc.linear_preimage N
    have hz' : -((j : ℂ) + α) ∈ (fun w : ℂ => -w) ⁻¹' U := by
      simpa only [Set.mem_preimage, neg_neg] using hz
    have h := hasMellin_lowerRemainder_of_between (by linarith : 0 < β + 1)
      hGLoc (hQ m hm) hGtop (isMellinContinuationOn_comp_inv hM) hU'
      hz' hstrip.1 hstrip.2 (by simp; linarith [show 0 ≤ (j : ℝ) by positivity])
    have h' : HasMellin (fun t => Q m t⁻¹) ((j : ℂ) + α) (Mh ((j : ℂ) + α)) :=
      ⟨mellinConvergent_comp_inv_iff.mpr h.1, by simpa only [mellin_comp_inv, neg_neg] using h.2⟩
    refine hasMellin_congr_positive h' fun t (ht : 0 < t) => ?_
    simp only [Q, G, H, inv_inv]
    congr 1
    exact sum_congr rfl fun k _ => by rw [← heInv t⁻¹ (inv_pos.mpr ht) k, inv_inv]
  have hIntegrable : IntegrableOn (fun t : ℝ => f t * h (x * t)) (Ioi 0) := by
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
    have hfNear : f =O[𝓝[>] 0] fun t => t ^ (α - 1) := by
      simpa using sub_sum_range_rpow_isBigO_of_le (Nat.zero_le n) hfn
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
  let P (j : ℕ) (t : ℝ) := a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ) *
    H (j + (1 - e)) (x * t)
  let B (k : ℕ) (t : ℝ) := b k * (((x * t) ^ (-(k : ℝ) - β) : ℝ) : ℂ) * F (k + e) t
  have hPi (j : ℕ) (hj : j ∈ range n) : IntegrableOn (P j) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), P j t) =
        a j * Mh ((j : ℂ) + α) * ((x ^ (-(j : ℝ) - α) : ℝ) : ℂ) := by
    let s : ℂ := (j : ℂ) + α
    let Y (t : ℝ) := (t : ℂ) ^ (s - 1) • H (j + (1 - e)) (x * t)
    have hY : IntegrableOn Y (Ioi 0) :=
      (MellinConvergent.comp_mul_left hx).mpr (hH j hj).1
    have hEq : EqOn (fun t => a j * Y t) (P j) (Ioi 0) := fun t (ht : 0 < t) => by
      simp only [Y, P, s, smul_eq_mul, ofReal_cpow ht.le, ofReal_sub, ofReal_add,
        ofReal_natCast, ofReal_one, mul_assoc]
    refine ⟨IntegrableOn.congr_fun (hY.const_mul (a j)) hEq measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hEq.symm, integral_const_mul]
    change a j * mellin (fun t => H (j + (1 - e)) (x * t)) s = _
    rw [mellin_comp_mul_left _ s hx, (hH j hj).2, smul_eq_mul, ofReal_cpow hx.le,
      ofReal_sub, ofReal_neg, ofReal_natCast, show -s = -(j : ℂ) - α by dsimp [s]; ring]
    ac_rfl
  have hBi (k : ℕ) (hk : k ∈ range n) : IntegrableOn (B k) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), B k t) =
        b k * Mf (1 - (k : ℂ) - β) * ((x ^ (-(k : ℝ) - β) : ℝ) : ℂ) := by
    let s : ℂ := 1 - (k : ℂ) - β
    let Y (t : ℝ) := (t : ℂ) ^ (s - 1) • F (k + e) t
    let C : ℂ := b k * ((x ^ (-(k : ℝ) - β) : ℝ) : ℂ)
    have hY : IntegrableOn Y (Ioi 0) := (hF k hk).1
    have hEq : EqOn (fun t => C * Y t) (B k) (Ioi 0) := fun t (ht : 0 < t) => by
      have hs : s - 1 = -(k : ℂ) - β := by dsimp [s]; ring
      simp only [C, Y, B, hs, smul_eq_mul, Real.mul_rpow hx.le ht.le, ofReal_mul,
        ofReal_cpow ht.le, ofReal_sub, ofReal_neg, ofReal_natCast, mul_assoc]
    refine ⟨IntegrableOn.congr_fun (hY.const_mul C) hEq measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hEq.symm, integral_const_mul]
    change C * mellin (F (k + e)) s = _
    rw [(hF k hk).2]
    dsimp [C]
    ring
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

/-- Above the last subtracted power and below the first retained one, the continued Mellin
transform equals the convergent Mellin transform of the remainder. -/
theorem mellin_eq_stieltjesRemainder_of_between {f : ℝ → ℂ} {α : ℝ} {a : ℕ → ℂ}
    (hf : IsStieltjesExpansion f α a) {M : ℂ → ℂ} (hM : IsMellinContinuation f α M)
    {n : ℕ} (hn : 1 ≤ n) {ζ : ℂ} (hlo : (n : ℝ) + α - 1 < ζ.re) (hhi : ζ.re < (n : ℝ) + α)
    (hconv : MellinConvergent (stieltjesRemainder f α a n) ζ) :
    M ζ = mellin (stieltjesRemainder f α a n) ζ := by
  obtain ⟨hdM, σ, hσ₀, hσα, hStrip⟩ := hM
  let c : ℝ := (σ + α) / 2
  have hcσ : σ < c := by dsimp [c]; linarith
  have hcα : c < α := by dsimp [c]; linarith
  let g : ℝ → ℂ := fun t => f t⁻¹
  let G : ℂ → ℂ := fun w => M (-w)
  have hcg : MellinConvergent g (-(c : ℂ)) := mellinConvergent_comp_inv_iff.mpr (by
    simpa using (hStrip (c : ℂ) (by simpa using hcσ) (by simpa using hcα)).1)
  have hloc : ∀ R : ℝ, 0 < R → IntegrableOn g (Ioc 0 R) := by
    intro R _
    have hp : Continuous (fun t : ℝ => ((t ^ (c + 1) : ℝ) : ℂ)) := by
      exact Complex.continuous_ofReal.comp (Real.continuous_rpow_const (by linarith : 0 ≤ c + 1))
    have hi := IntegrableOn.continuousOn_mul_of_subset hp.continuousOn
      (hcg.mono_set (Ioc_subset_Ioi_self : Ioc 0 R ⊆ Ioi 0))
      isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
    refine hi.congr_fun (fun t ht => ?_) measurableSet_Ioc
    simp only [smul_eq_mul, ofReal_cpow ht.1.le, ← mul_assoc,
      ← Complex.cpow_add _ _ (ofReal_ne_zero.mpr ht.1.ne'),
      show ((c + 1 : ℝ) : ℂ) + (-(c : ℂ) - 1) = 0 by push_cast; ring, cpow_zero, one_mul]
  have hrw (t : ℝ) (ht : 0 < t) (k : ℕ) :
      (t⁻¹) ^ (-((k : ℝ) + α)) = t ^ ((k : ℝ) + α + 1 - 1) := by
    rw [add_sub_cancel_right, Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv]
  have hfun : (fun t : ℝ => stieltjesRemainder f α a n t⁻¹) =ᶠ[𝓝[>] 0]
      (fun t : ℝ => g t - ∑ k ∈ range n,
        a k * ((t ^ ((k : ℝ) + (α + 1) - 1) : ℝ) : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [g, stieltjesRemainder_def]
    congr 1
    exact sum_congr rfl fun k _ => by rw [hrw t ht, ← add_assoc]
  have hrem : (fun t : ℝ => g t - ∑ k ∈ range n,
        a k * ((t ^ ((k : ℝ) + (α + 1) - 1) : ℝ) : ℂ)) =O[𝓝[>] 0]
      (fun t : ℝ => t ^ ((n : ℝ) + (α + 1) - 1)) := by
    refine ((hf.expansion n).comp_tendsto tendsto_inv_nhdsGT_zero).congr' hfun ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simpa only [Function.comp_apply, add_assoc, add_sub_cancel_right] using hrw t ht n
  let z : ℂ := -ζ
  let B : ℝ := (n : ℝ) + α
  let δ : ℝ := (B - ζ.re) / 2
  have hδ : 0 < δ := by dsimp [δ, B]; linarith
  let slope : ℝ := if 0 ≤ z.im then δ / (1 + |z.im|) else -(δ / (1 + |z.im|))
  have hslope : slope ≠ 0 := by
    dsimp [slope]
    have hne : δ / (1 + |z.im|) ≠ 0 := (div_pos hδ (by positivity)).ne'
    split_ifs <;> simp [hne]
  have hm : slope * z.im = δ * (|z.im| / (1 + |z.im|)) := by
    dsimp [slope]
    split_ifs with h
    · rw [abs_of_nonneg h]
      ring
    · rw [abs_of_nonpos (le_of_not_ge h)]
      ring
  have hm₀ : 0 ≤ slope * z.im := by rw [hm]; positivity
  have hm₁ : slope * z.im ≤ δ := by
    rw [hm]
    exact mul_le_of_le_one_right hδ.le (div_le_one_of_le₀ (by linarith) (by positivity))
  let coord : ℂ →L[ℝ] ℝ := slope • Complex.imCLM - Complex.reCLM
  let N : ℝ := coord z
  have hN : N = slope * z.im + ζ.re := by
    change slope * z.im - (-ζ).re = _
    rw [neg_re, sub_neg_eq_add]
  have hN₀ : B - 1 < N := by rw [hN]; linarith [show B - 1 < ζ.re from hlo]
  have hN₁ : N < B := by rw [hN]; dsimp [δ] at hm₁; linarith
  let margin : ℝ := min (N - (B - 1)) (B - N) / 2
  have hmargin : 0 < margin := div_pos (lt_min (sub_pos.mpr hN₀) (sub_pos.mpr hN₁)) (by norm_num)
  let U : Set ℂ := {w | w.re < -σ} ∩ ({w | N - margin < coord w} ∩ {w | coord w < N + margin})
  have ho : IsOpen U := (isOpen_lt continuous_re continuous_const).inter
    ((isOpen_lt continuous_const coord.continuous).inter
      (isOpen_lt coord.continuous continuous_const))
  have hlin (L : ℂ →L[ℝ] ℝ) : IsLinearMap ℝ L := ⟨map_add L, map_smul L⟩
  have hu : Convex ℝ U := (convex_halfSpace_lt (hlin Complex.reCLM) _).inter
    ((convex_halfSpace_gt (hlin coord) _).inter (convex_halfSpace_lt (hlin coord) _))
  let V : Set ℂ := U ∩ {w | -α < w.re}
  have hV : IsOpen V := ho.inter (isOpen_lt continuous_const continuous_re)
  have hVN : V.Nonempty := by
    let w : ℂ := -(c : ℂ) + (((N - c) / slope : ℝ) : ℂ) * I
    have hw : w.re = -c := by simp [w, mul_re]
    have hwi : w.im = (N - c) / slope := by simp [w, mul_im]
    have hwc : coord w = N := by
      change slope * w.im - w.re = N
      rw [hwi, hw]
      field_simp
      ring
    refine ⟨w, ?_⟩
    change (w.re < -σ ∧ N - margin < coord w ∧ coord w < N + margin) ∧ -α < w.re
    rw [hw, hwc]
    exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩
  have hG : IsMellinContinuationOn g G U := by
    refine ⟨ho, hu.isPreconnected, ?_, V, inter_subset_left, hV, hVN, ?_⟩
    · refine hdM.comp differentiableOn_id.neg fun w hw => ?_
      refine ⟨by simp only [neg_re]; linarith [show w.re < -σ from hw.1], fun k he => ?_⟩
      have hw' : w = -((k : ℂ) + α) := by linear_combination -he
      have hl := hw.2.1
      have hh := hw.2.2
      have hcPole : coord (-((k : ℂ) + α)) = (k : ℝ) + α := by
        change slope * (-((k : ℂ) + α)).im - (-((k : ℂ) + α)).re = _
        simp
      change N - margin < coord w at hl
      change coord w < N + margin at hh
      rw [hw', hcPole] at hl hh
      by_cases hk : k < n
      · have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hk)
        have hm : margin ≤ (N - (B - 1)) / 2 :=
          div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        dsimp [B] at hm hN₀
        linarith
      · have hk' : (n : ℝ) ≤ k := by exact_mod_cast (le_of_not_gt hk)
        have hm : margin ≤ (B - N) / 2 :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        dsimp [B] at hm hN₁
        linarith
    · intro w hw
      obtain ⟨hi, he⟩ := hStrip (-w) (by simp only [neg_re]; linarith [show w.re < -σ from hw.1.1])
        (by simp only [neg_re]; linarith [show -α < w.re from hw.2])
      exact ⟨mellinConvergent_comp_inv_iff.mpr hi, he.trans (mellin_comp_inv f w).symm⟩
  have hζσ : σ < ζ.re := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hz : z ∈ U := by
    change (-ζ).re < -σ ∧ N - margin < coord z ∧ coord z < N + margin
    change (-ζ).re < -σ ∧ N - margin < N ∧ N < N + margin
    rw [neg_re]
    exact ⟨by linarith, by linarith, by linarith⟩
  have eqRem : (fun t : ℝ => g t - ∑ k ∈ range n,
        a k * ((t ^ ((k : ℝ) + (α + 1) - 1) : ℝ) : ℂ)) =ᵐ[volume.restrict (Ioi 0)]
      (fun t => stieltjesRemainder f α a n t⁻¹) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t (ht : 0 < t)
    simp only [g, stieltjesRemainder_def]
    congr 1
    exact sum_congr rfl fun k _ => by rw [hrw t ht, ← add_assoc]
  have convInv : MellinConvergent (fun t => stieltjesRemainder f α a n t⁻¹) z :=
    mellinConvergent_comp_inv_iff.2 (by simpa [z] using hconv)
  have hconv' : MellinConvergent (fun t : ℝ => g t - ∑ k ∈ range n,
      a k * ((t ^ ((k : ℝ) + (α + 1) - 1) : ℝ) : ℂ)) z := by
    exact convInv.congr (eqRem.symm.mono fun t ht =>
      congrArg (fun x : ℂ => (t : ℂ) ^ (z - 1) • x) ht)
  have he := mellin_continuation_eq_mellin_remainder' (by linarith [hf.alpha_pos] : 0 < α + 1)
    hloc hrem hG hu hz (by simp [z]; linarith) (by simp [z]; linarith) hconv'
  have hm : mellin (fun t : ℝ => g t - ∑ k ∈ range n,
      a k * ((t ^ ((k : ℝ) + (α + 1) - 1) : ℝ) : ℂ)) z =
      mellin (fun t => stieltjesRemainder f α a n t⁻¹) z :=
    integral_congr_ae (eqRem.mono fun t ht => congrArg (fun x : ℂ => (t : ℂ) ^ (z - 1) • x) ht)
  rw [hm, mellin_comp_inv] at he
  simpa only [G, z, neg_neg] using he


/-- In the nonintegral Stieltjes expansion the moment at `j+1` is an ordinary Mellin integral. -/
theorem mellin_eq_stieltjesRemainder_of_lt_one {f : ℝ → ℂ} {α : ℝ} {a : ℕ → ℂ}
    (hf : IsStieltjesExpansion f α a) (hα : α < 1) {M : ℂ → ℂ}
    (hM : IsMellinContinuation f α M) (j : ℕ)
    (hconv : MellinConvergent (stieltjesRemainder f α a (j + 1)) ((j : ℂ) + 1)) :
    M ((j : ℂ) + 1) = mellin (stieltjesRemainder f α a (j + 1)) ((j : ℂ) + 1) := by
  refine mellin_eq_stieltjesRemainder_of_between hf hM (Nat.succ_pos j) ?_ ?_ hconv
  · simp; linarith
  · simp; linarith [hf.alpha_pos]

/-- The locally integrable function in a Stieltjes expansion is measurable on the whole ray. -/
theorem IsStieltjesExpansion.aestronglyMeasurable {f : ℝ → ℂ} {α : ℝ} {a : ℕ → ℂ}
    (hf : IsStieltjesExpansion f α a) : AEStronglyMeasurable f (volume.restrict (Ioi 0)) :=
  (locallyIntegrableOn_positive_of_integrableOn_Ioc hf.locallyIntegrable).aestronglyMeasurable

/-- The subtracted Stieltjes remainder is a.e. strongly measurable on the positive ray. -/
theorem IsStieltjesExpansion.aestronglyMeasurable_remainder
    {f : ℝ → ℂ} {α : ℝ} {a : ℕ → ℂ} (hf : IsStieltjesExpansion f α a) (n : ℕ) :
    AEStronglyMeasurable (stieltjesRemainder f α a n) (volume.restrict (Ioi 0)) :=
  hf.aestronglyMeasurable.sub (by
    exact (by fun_prop : Measurable fun t : ℝ =>
      ∑ s ∈ range n, a s * ((t ^ (-(s + α)) : ℝ) : ℂ)).aestronglyMeasurable)

/-- The Mellin transform of a subtracted Stieltjes remainder converges between the last
subtracted power and the first retained one. An initial Mellin integral controls the low tail. -/
theorem mellinConvergent_stieltjesRemainder_of_between {f : ℝ → ℂ} {α : ℝ} {a : ℕ → ℂ}
    (hf : IsStieltjesExpansion f α a) {w ζ : ℂ} (hw : MellinConvergent f w) (hwζ : w.re ≤ ζ.re)
    {n : ℕ} (hlo : (n : ℝ) + α - 1 < ζ.re) (hhi : ζ.re < (n : ℝ) + α) :
    MellinConvergent (stieltjesRemainder f α a n) ζ := by
  let r := stieltjesRemainder f α a n
  have hmeas : AEStronglyMeasurable r (volume.restrict (Ioi 0)) :=
    hf.aestronglyMeasurable_remainder n
  change MellinConvergent r ζ
  rw [MellinConvergent, mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hmeas]
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have hF : IntegrableOn (fun t : ℝ => t ^ (ζ.re - 1) * ‖f t‖) (Ioc 0 1) := by
      have hw' := (mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi
        hf.aestronglyMeasurable).mp hw
      refine (hw'.mono_set Set.Ioc_subset_Ioi_self).mono' ?_
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_))
      · exact ((by fun_prop : Measurable fun t : ℝ => t ^ (ζ.re - 1)).aestronglyMeasurable.mul
          (hf.aestronglyMeasurable.mono_set Set.Ioc_subset_Ioi_self).norm)
      · rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith)) (norm_nonneg _)
    have hterm (k : ℕ) (hk : k ∈ range n) :
        IntegrableOn (fun t : ℝ => ‖a k‖ * t ^ (ζ.re - 1 - ((k : ℝ) + α))) (Ioc 0 1) := by
      have hkn : (k : ℝ) + 1 ≤ n := by exact_mod_cast (Finset.mem_range.mp hk)
      refine Integrable.const_mul ?_ _
      have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (r := ζ.re - 1 - ((k : ℝ) + α)) (by linarith)
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
    refine (hF.add (integrable_finsetSum _ hterm)).mono' ?_
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_))
    · exact (by fun_prop : Measurable fun t : ℝ => t ^ (ζ.re - 1)).aestronglyMeasurable.mul
        (hmeas.mono_set Set.Ioc_subset_Ioi_self).norm
    · rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (norm_nonneg _))]
      unfold r
      rw [stieltjesRemainder_def]
      calc
        _ ≤ t ^ (ζ.re - 1) * (‖f t‖ + ∑ k ∈ range n, ‖a k‖ * t ^ (-((k : ℝ) + α))) := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht.1.le _)
          apply (norm_sub_le _ _).trans
          apply add_le_add_right
          refine (norm_sum_le (range n) (fun k : ℕ =>
            a k * ((t ^ (-((k : ℝ) + α)) : ℝ) : ℂ))).trans ?_
          refine sum_le_sum fun k _ => ?_
          rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
        _ = _ := by
          simp only [Pi.add_apply, mul_add, mul_sum]
          congr 1
          refine sum_congr rfl fun k _ => ?_
          rw [mul_left_comm, ← Real.rpow_add ht.1, ← sub_eq_add_neg]
  · obtain ⟨C, hC⟩ := (hf.expansion n).bound
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hC
    let T := max T₀ 1
    have hT : 1 ≤ T := le_max_right _ _
    rw [← Ioc_union_Ioi_eq_Ioi hT]
    refine IntegrableOn.union ?_ ?_
    · have hfT := (hf.locallyIntegrable T (zero_lt_one.trans_le hT)).mono_set
        (show Ioc (1 : ℝ) T ⊆ Ioc 0 T from Ioc_subset_Ioc_left zero_le_one)
      have hsmall : IntegrableOn r (Ioc 1 T) := by
        unfold r
        refine hfT.sub (integrable_finsetSum _ fun k _ => ?_)
        refine (ContinuousOn.integrableOn_Icc
          (continuousOn_const.mul ?_)).mono_set Ioc_subset_Icc_self
        exact Complex.continuous_ofReal.continuousOn.comp
          (continuousOn_id.rpow_const (fun t ht =>
            Or.inl (show t ≠ 0 from (zero_lt_one.trans_le ht.1).ne')))
          (fun _ _ => mem_univ _)
      exact IntegrableOn.continuousOn_mul_of_subset
        (continuousOn_id.rpow_const (fun t (ht : t ∈ Icc 1 T) =>
          Or.inl (show t ≠ 0 from (zero_lt_one.trans_le ht.1).ne'))) hsmall.norm
        isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
    · have hTpos : 0 < T := zero_lt_one.trans_le hT
      have hmajor := (integrableOn_Ioi_rpow_of_lt (a := ζ.re - 1 - ((n : ℝ) + α))
        (by linarith) hTpos).const_mul C
      refine hmajor.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall fun t (ht : T < t) => ?_))
      · exact (by fun_prop : Measurable fun t : ℝ => t ^ (ζ.re - 1)).aestronglyMeasurable.mul
          (hmeas.mono_set (Set.Ioi_subset_Ioi hTpos.le)).norm
      · have ht₀ := hTpos.trans ht
        have hn := hT₀ t ((le_max_left _ _).trans ht.le)
        change ‖r t‖ ≤ C * ‖t ^ (-((n : ℝ) + α))‖ at hn
        rw [Real.norm_of_nonneg (by positivity)] at hn ⊢
        calc
          _ ≤ t ^ (ζ.re - 1) * (C * t ^ (-((n : ℝ) + α))) :=
            mul_le_mul_of_nonneg_left hn (by positivity)
          _ = _ := by rw [mul_left_comm, ← Real.rpow_add ht₀, ← sub_eq_add_neg]

/-- Convergence at two real exponents gives continuity of the Mellin transform between them. -/
private lemma continuousAt_mellin_of_bounds {g : ℝ → ℂ} {lo hi : ℝ} {w : ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hlo : MellinConvergent g (lo : ℂ)) (hhi : MellinConvergent g (hi : ℂ))
    (hlw : lo < w.re) (hwh : w.re < hi) : ContinuousAt (mellin g) w := by
  let bound : ℝ → ℝ := fun t => t ^ (lo - 1) * ‖g t‖ + t ^ (hi - 1) * ‖g t‖
  have hnorm {s : ℂ} := mellin_convergent_iff_norm (s := s) Set.Subset.rfl measurableSet_Ioi hg
  have hbound : IntegrableOn bound (Ioi 0) := by
    exact (by simpa only [ofReal_re] using hnorm.mp hlo :
      IntegrableOn (fun t => t ^ (lo - 1) * ‖g t‖) (Ioi 0)).add
      (by simpa only [ofReal_re] using hnorm.mp hhi)
  unfold ContinuousAt mellin
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound ?_
  · exact Eventually.of_forall fun s =>
      (by fun_prop : Measurable fun t : ℝ => (t : ℂ) ^ (s - 1)).aestronglyMeasurable.smul hg
  · have hmem : ∀ᶠ s in 𝓝 w, s.re ∈ Set.Ioo lo hi :=
      (continuous_re.tendsto w).eventually (isOpen_Ioo.mem_nhds ⟨hlw, hwh⟩)
    filter_upwards [hmem] with s hs
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t (ht : 0 < t)
    rw [norm_smul, norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re]
    have hb (x y : ℝ) (h : t ^ (s.re - 1) ≤ t ^ (x - 1)) :
        t ^ (s.re - 1) * ‖g t‖ ≤ t ^ (x - 1) * ‖g t‖ + t ^ (y - 1) * ‖g t‖ :=
      (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
    rcases le_or_gt t 1 with ht' | ht'
    · exact hb lo hi (Real.rpow_le_rpow_of_exponent_ge ht ht' (by linarith [hs.1]))
    · simpa only [bound, add_comm] using hb hi lo
        (Real.rpow_le_rpow_of_exponent_le ht'.le (by linarith [hs.2]))
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t (ht : 0 < t)
    have h : Continuous (fun s : ℂ => (t : ℂ) ^ (s - 1)) :=
      (continuous_const_cpow' (ofReal_ne_zero.mpr ht.ne')).comp (by fun_prop)
    exact (h.smul continuous_const).continuousAt

/-- The Mellin transform of `t^c` on `(0, 1]` is `1/(s+c)` for `0 < ℜ(s+c)`. -/
private lemma hasMellin_cpow_Ioc_one (c : ℂ) {s : ℂ} (hs : 0 < (s + c).re) :
    HasMellin ((Set.Ioc 0 1).indicator fun t : ℝ => (t : ℂ) ^ c) s (1 / (s + c)) := by
  have hre : -1 < (s - 1 + c).re := by
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re] at hs ⊢
    linarith
  have hint := intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := 1) hre
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hint
  have heq : EqOn
      (fun t : ℝ => (t : ℂ) ^ (s - 1) • (Set.Ioc 0 1).indicator
        (fun t : ℝ => (t : ℂ) ^ c) t)
      ((Set.Ioc 0 1).indicator fun t : ℝ => (t : ℂ) ^ (s - 1 + c)) (Set.Ioi 0) := by
    intro t (ht : 0 < t)
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    by_cases h1 : t ∈ Set.Ioc 0 1
    · simp only [indicator_of_mem h1, smul_eq_mul, Complex.cpow_add _ _ ht0]
    · simp [h1]
  refine ⟨IntegrableOn.congr_fun
    ((integrable_indicator_iff measurableSet_Ioc).2 hint).integrableOn heq.symm
    measurableSet_Ioi, ?_⟩
  have hzero : (s - 1 + c + 1) ≠ 0 := by
    intro h
    have hz := congrArg Complex.re h
    simp only [add_re, sub_re, one_re, zero_re] at hz
    simp only [add_re] at hs
    linarith
  unfold mellin
  rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.2 Set.Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le zero_le_one, integral_cpow (Or.inl hre)]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, Complex.one_cpow,
    Complex.zero_cpow hzero, sub_zero]
  ring_nf

/-- At the pole `j+1` the Mellin finite part uses the `j`-th remainder up to one and the
`(j+1)`-st remainder above one. -/
@[expose]
def stieltjesLogRemainder (f : ℝ → ℂ) (a : ℕ → ℂ) (j : ℕ) (t : ℝ) : ℂ :=
  if t ≤ 1 then stieltjesRemainder f 1 a j t else stieltjesRemainder f 1 a (j + 1) t

/-- The two branches of the logarithmic Stieltjes remainder. -/
theorem stieltjesLogRemainder_def (f : ℝ → ℂ) (a : ℕ → ℂ) (j : ℕ) (t : ℝ) :
    stieltjesLogRemainder f a j t =
      if t ≤ 1 then stieltjesRemainder f 1 a j t
      else stieltjesRemainder f 1 a (j + 1) t := rfl

/-- The logarithmic remainder restores the last subtracted term on `(0, 1]`. -/
theorem stieltjesLogRemainder_eq_add_indicator {f : ℝ → ℂ} {a : ℕ → ℂ} {j : ℕ}
    {t : ℝ} (ht : 0 < t) :
    stieltjesLogRemainder f a j t = stieltjesRemainder f 1 a (j + 1) t +
      a j * (Set.Ioc 0 1).indicator (fun u : ℝ => (u : ℂ) ^ (-((j : ℂ) + 1))) t := by
  have hpow : (((t ^ (-((j : ℝ) + 1)) : ℝ)) : ℂ) = (t : ℂ) ^ (-((j : ℂ) + 1)) := by
    rw [ofReal_cpow ht.le]
    push_cast
    rfl
  by_cases h : t ≤ 1
  · rw [stieltjesLogRemainder, ite_eq_left h, indicator_of_mem (show t ∈ Set.Ioc 0 1 from ⟨ht, h⟩),
      stieltjesRemainder_def, stieltjesRemainder_def, sum_range_succ, hpow]
    ring
  · rw [stieltjesLogRemainder, ite_eq_right h,
      indicator_of_notMem (fun ht' : t ∈ Set.Ioc 0 1 => h ht'.2)]
    simp

/-- The logarithmic remainder subtracts one extra term on `(1, ∞)`. -/
private theorem stieltjesLogRemainder_eq_sub_indicator {f : ℝ → ℂ} {a : ℕ → ℂ} {j : ℕ}
    {t : ℝ} (ht : 0 < t) :
    stieltjesLogRemainder f a j t = stieltjesRemainder f 1 a j t -
      a j * (Set.Ioi 1).indicator (fun u : ℝ => (u : ℂ) ^ (-((j : ℂ) + 1))) t := by
  rw [stieltjesLogRemainder_eq_add_indicator ht, stieltjesRemainder_def,
    stieltjesRemainder_def, sum_range_succ, ofReal_cpow ht.le]
  push_cast
  by_cases h : t ≤ 1
  · rw [indicator_of_mem (show t ∈ Set.Ioc 0 1 from ⟨ht, h⟩),
      indicator_of_notMem (show t ∉ Set.Ioi 1 from not_lt.mpr h)]
    simp only [mul_zero, sub_zero]
    ring
  · rw [indicator_of_mem (show t ∈ Set.Ioi 1 from lt_of_not_ge h),
      indicator_of_notMem (fun ht' : t ∈ Set.Ioc 0 1 => h ht'.2)]
    ring

/-- Mellin transform of the logarithmic remainder below the next pole. -/
private lemma hasMellin_stieltjesLogRemainder_of_lt
    {f : ℝ → ℂ} {a : ℕ → ℂ} (hf : IsStieltjesExpansion f 1 a)
    {M : ℂ → ℂ} (hM : IsMellinContinuation f 1 M) {j : ℕ} {σ : ℝ} (hσ1 : σ < 1)
    (hσ : ∀ s : ℂ, σ < s.re → s.re < 1 → HasMellin f s (M s))
    {s : ℂ} (hσs : σ < s.re) (hlo : (j : ℝ) < s.re) (hhi : s.re < (j : ℝ) + 1) :
    HasMellin (stieltjesLogRemainder f a j) s (M s + a j / (s - ((j : ℂ) + 1))) := by
  have hbase : HasMellin (stieltjesRemainder f 1 a j) s (M s) := by
    by_cases hj : j = 0
    · subst j
      have heq : stieltjesRemainder f 1 a 0 = f := by ext t; simp [stieltjesRemainder_def]
      rw [heq]
      exact hσ s hσs (by simpa using hhi)
    · let c : ℝ := (σ + min 1 s.re) / 2
      have hm : σ < min 1 s.re := lt_min hσ1 hσs
      have hc : σ < c := by dsimp [c]; linarith
      have hcm : c < min 1 s.re := by dsimp [c]; linarith
      have hconv := mellinConvergent_stieltjesRemainder_of_between hf
        (hσ (c : ℂ) (by simpa using hc) (by simpa using hcm.trans_le (min_le_left _ _))).1
        (by simpa using hcm.le.trans (min_le_right _ _)) (n := j) (by linarith) hhi
      exact ⟨hconv, (mellin_eq_stieltjesRemainder_of_between hf hM
        (Nat.one_le_iff_ne_zero.mpr hj) (by linarith) hhi hconv).symm⟩
  have hpow := hasMellin_cpow_Ioi_one (-((j : ℂ) + 1)) (s := s)
    (by simpa [sub_eq_add_neg] using sub_neg.mpr hhi)
  have hc := hasMellin_const_mul (a := -a j) (fun _ => hpow)
  have hadd := hasMellin_add hbase.1 hc.1
  rw [hbase.2, hc.2] at hadd
  have hval : M s + -a j * (-1 / (s + -((j : ℂ) + 1))) =
      M s + a j / (s - ((j : ℂ) + 1)) := by simp [div_eq_mul_inv, sub_eq_add_neg]
  rw [hval] at hadd
  refine hasMellin_congr_positive hadd fun t (ht : 0 < t) => ?_
  rw [stieltjesLogRemainder_eq_sub_indicator ht]
  simp [sub_eq_add_neg]

/-- Mellin transform of the logarithmic remainder above the pole. -/
private lemma hasMellin_stieltjesLogRemainder_of_gt
    {f : ℝ → ℂ} {a : ℕ → ℂ} (hf : IsStieltjesExpansion f 1 a)
    {M : ℂ → ℂ} (hM : IsMellinContinuation f 1 M) {j : ℕ} {σ : ℝ} (hσ1 : σ < 1)
    (hσ : ∀ s : ℂ, σ < s.re → s.re < 1 → HasMellin f s (M s)) {s : ℂ}
    (hlo : (j : ℝ) + 1 < s.re) (hhi : s.re < (j : ℝ) + 2) :
    HasMellin (stieltjesLogRemainder f a j) s (M s + a j / (s - ((j : ℂ) + 1))) := by
  let c : ℝ := (σ + 1) / 2
  have hc : σ < c := by dsimp [c]; linarith
  have hc1 : c < 1 := by dsimp [c]; linarith
  have hconv := mellinConvergent_stieltjesRemainder_of_between hf
    (hσ (c : ℂ) (by simpa using hc) (by simpa using hc1)).1
    (by simp; linarith [show 0 ≤ (j : ℝ) by positivity]) (n := j + 1)
    (by push_cast; linarith) (by push_cast; linarith)
  have hbase := mellin_eq_stieltjesRemainder_of_between hf hM (Nat.succ_pos j)
    (by push_cast; linarith) (by push_cast; linarith) hconv
  have hpow := hasMellin_cpow_Ioc_one (-((j : ℂ) + 1)) (s := s)
    (by simpa [sub_eq_add_neg] using sub_pos.mpr hlo)
  have hc' := hasMellin_const_mul (a := a j) (fun _ => hpow)
  have hadd := hasMellin_add hconv hc'.1
  rw [← hbase, hc'.2] at hadd
  refine hasMellin_congr_positive
    (by simpa only [div_eq_mul_inv, sub_eq_add_neg, one_mul] using hadd) fun t (ht : 0 < t) => ?_
  exact (stieltjesLogRemainder_eq_add_indicator ht).symm

/-- The finite part of the Mellin transform is a convergent integral after splitting at one. -/
theorem hasMellin_stieltjesLogRemainder {f : ℝ → ℂ} {a : ℕ → ℂ}
    (hf : IsStieltjesExpansion f 1 a) {M : ℂ → ℂ} (hM : IsMellinContinuation f 1 M) (j : ℕ) :
    HasMellin (stieltjesLogRemainder f a j) ((j : ℂ) + 1)
      (stieltjesLogCoeff M a j) := by
  obtain ⟨hdM, σ, hσ₀, hσ1, hσ⟩ := hM
  have hσ' (z : ℂ) (hlo : σ < z.re) (hhi : z.re < 1) : HasMellin f z (M z) :=
    ⟨(hσ z hlo hhi).1, (hσ z hlo hhi).2.symm⟩
  let w₀ : ℂ := (j : ℂ) + 1
  let g : ℝ → ℂ := stieltjesLogRemainder f a j
  let r : ℝ := min (1 / 2) ((1 - σ) / 2)
  have hr : 0 < r := by dsimp [r]; exact lt_min (by norm_num) (by linarith)
  have hr1 : r ≤ 1 / 2 := min_le_left _ _
  have hrσ : r ≤ (1 - σ) / 2 := min_le_right _ _
  have hw₀ : w₀.re = (j : ℝ) + 1 := by simp [w₀]
  have hleft : σ < w₀.re - r ∧ (j : ℝ) < w₀.re - r := by rw [hw₀]; constructor <;> linarith
  have hright : w₀.re + r < (j : ℝ) + 2 := by rw [hw₀]; linarith
  have hlower {w : ℂ} (hσw : σ < w.re) (hlo : (j : ℝ) < w.re) (hhi : w.re < w₀.re) :
      HasMellin g w (M w + a j / (w - w₀)) :=
    hasMellin_stieltjesLogRemainder_of_lt hf ⟨hdM, σ, hσ₀, hσ1, hσ⟩ hσ1 hσ'
      hσw hlo (hhi.trans_eq hw₀)
  have hupper {w : ℂ} (hlo : w₀.re < w.re) (hhi : w.re < (j : ℝ) + 2) :
      HasMellin g w (M w + a j / (w - w₀)) :=
    hasMellin_stieltjesLogRemainder_of_gt hf ⟨hdM, σ, hσ₀, hσ1, hσ⟩ hσ1 hσ'
      (hw₀.symm.trans_lt hlo) hhi
  have hl : MellinConvergent g ((w₀.re - r : ℝ) : ℂ) := (hlower
    (by simpa only [ofReal_re] using hleft.1)
    (by simpa only [ofReal_re] using hleft.2)
    (by simpa only [ofReal_re] using sub_lt_self w₀.re hr)).1
  have hu : MellinConvergent g ((w₀.re + r : ℝ) : ℂ) := (hupper
    (by simpa only [ofReal_re] using lt_add_of_pos_right w₀.re hr)
    (by simpa only [ofReal_re] using hright)).1
  have hg : AEStronglyMeasurable g (volume.restrict (Ioi 0)) := by
    have hremainder := hf.aestronglyMeasurable_remainder j
    have hpow : Measurable
        ((Set.Ioi 1).indicator fun t : ℝ => (t : ℂ) ^ (-((j : ℂ) + 1))) :=
      (by fun_prop : Measurable fun t : ℝ => (t : ℂ) ^ (-((j : ℂ) + 1))).indicator
        measurableSet_Ioi
    refine (hremainder.sub
      ((aestronglyMeasurable_const (b := a j)).mul hpow.aestronglyMeasurable)).congr ?_
    exact (ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun t ht => (stieltjesLogRemainder_eq_sub_indicator ht).symm)
  have hbounds {w : ℂ} (hw : w ∈ Metric.ball w₀ r) : w₀.re - r < w.re ∧ w.re < w₀.re + r := by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have h := (abs_re_le_norm (w - w₀)).trans_lt hw
    rw [sub_re, abs_lt] at h
    constructor <;> linarith [h.1, h.2]
  have hcont {w : ℂ} (hw : w ∈ Metric.ball w₀ r) : ContinuousAt (mellin g) w :=
    continuousAt_mellin_of_bounds hg hl hu (hbounds hw).1 (hbounds hw).2
  have hball : Metric.ball w₀ r ∈ 𝓝 w₀ := Metric.ball_mem_nhds _ hr
  have hcurved {w : ℂ} (hw : w ∈ Metric.ball w₀ r) (hwneq : w ≠ w₀)
      (hwre : w.re = w₀.re) : mellin g w = M w + a j / (w - w₀) := by
    let B : Set ℂ := Metric.ball w₀ r \ {w₀}
    have hB : IsOpen B := Metric.isOpen_ball.sdiff isClosed_singleton
    have hDM : ∀ u ∈ B, 0 < u.re ∧ ∀ k : ℕ, u ≠ (k : ℂ) + 1 := by
      intro u hu
      refine ⟨hσ₀.trans_lt (hleft.1.trans (hbounds hu.1).1), ?_⟩
      intro k hk
      by_cases hkj : k = j
      · exact hu.2 (by simpa [hkj, w₀] using hk)
      · have hb := hbounds hu.1
        simp only [hw₀, hk, add_re, natCast_re, one_re] at hb
        have hcast : k + 1 ≤ j ∨ j + 1 ≤ k := by omega
        rcases hcast with h | h
        · have hh : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
          linarith [hb.1]
        · have hh : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
          linarith [hb.2]
    have hwb : w ∈ B := ⟨hw, hwneq⟩
    have hMw := ((hdM.mono hDM).continuousOn w hwb).continuousAt (hB.mem_nhds hwb)
    have hF : ContinuousAt (fun u : ℂ => M u + a j / (u - w₀)) w :=
      hMw.add (continuousAt_const.div (continuous_id.sub continuous_const).continuousAt
        (sub_ne_zero.mpr hwneq))
    let ray : ℝ → ℂ := fun t => w + (t : ℂ)
    have hray : Tendsto ray (𝓝[>] (0 : ℝ)) (𝓝 w) := by
      have h : ContinuousAt ray 0 := continuousAt_const.add continuous_ofReal.continuousAt
      simpa [ray] using h.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique ((hcont hw).tendsto.comp hray) ((hF.tendsto.comp hray).congr' ?_)
    filter_upwards [hray.eventually (Metric.isOpen_ball.mem_nhds hw), self_mem_nhdsWithin]
      with t ht ht₀
    have ht₀ : 0 < t := ht₀
    have hwt : w₀.re < (ray t).re := by simp [ray, hwre, ht₀]
    exact (hupper hwt ((hbounds ht).2.trans hright)).2.symm
  have heq : mellin g =ᶠ[𝓝[≠] w₀] fun w => M w + a j / (w - w₀) := by
    filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with w hw hwneq
    rcases lt_trichotomy w.re w₀.re with h | h | h
    · exact (hlower (hleft.1.trans (hbounds hw).1) (hleft.2.trans (hbounds hw).1) h).2
    · exact hcurved hw hwneq h
    · exact (hupper h ((hbounds hw).2.trans hright)).2
  have hlim := ((hcont (Metric.mem_ball_self hr)).tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[≠] w₀ ≤ 𝓝 w₀)).congr' heq
  have hc : MellinConvergent g w₀ := by
    have hl' := (mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hg).mp hl
    have hu' := (mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hg).mp hu
    refine (mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hg).mpr
      ((hl'.add hu').mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall fun t (ht : 0 < t) => ?_)))
    · exact (by fun_prop : Measurable fun t : ℝ => t ^ (w₀.re - 1)).aestronglyMeasurable.mul
        hg.norm
    · rw [Real.norm_of_nonneg (by positivity)]
      simp only [Pi.add_apply, ofReal_re]
      rcases le_or_gt t 1 with ht' | ht'
      · exact (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_ge ht ht' (by linarith)) (norm_nonneg _)).trans
            (le_add_of_nonneg_right (by positivity))
      · exact (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le ht'.le (by linarith)) (norm_nonneg _)).trans
            (le_add_of_nonneg_left (by positivity))
  exact ⟨hc, hlim.limUnder_eq.symm⟩

end DLMF.AsymptoticApproximations
