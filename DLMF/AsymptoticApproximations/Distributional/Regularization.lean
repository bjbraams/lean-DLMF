/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AsymptoticApproximations.Distributional.Basic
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

/-- DLMF 2.6.57: the product of the expansions 2.6.55 and 2.6.56: for `x, t > 0`,
`f(t)h(xt) = ∑_{j,k<n} a_j b_k t^{j+α-1-k-β} x^{-k-β} + ∑_{j<n} a_j t^{j+α-1} h_n(xt)
  + ∑_{k<n} b_k x^{-k-β} t^{-k-β} f_n(t) + f_n(t) h_n(xt)`,
where `f_n = f - ∑_{j<n} a_j t^{j+α-1}` and `h_n = h - ∑_{k<n} b_k t^{-k-β}`. -/
@[dlmf 2.6.E57, dlmf 2.6.E55, dlmf 2.6.E56]
theorem mul_comp_mul_eq_expansion (f h : ℝ → ℂ) (a b : ℕ → ℂ) (α β : ℝ) (n : ℕ) {x t : ℝ}
    (hx : 0 < x) (ht : 0 < t) :
    let fn : ℝ → ℂ := fun t => f t - ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ)
    let hn : ℝ → ℂ := fun t => h t - ∑ k ∈ range n, b k * ((t ^ (-(k : ℝ) - β) : ℝ) : ℂ)
    f t * h (x * t) =
      ∑ j ∈ range n, ∑ k ∈ range n, a j * b k *
          ((t ^ ((j : ℝ) + α - 1 - k - β) * x ^ (-(k : ℝ) - β) : ℝ) : ℂ) +
        ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ) * hn (x * t) +
        ∑ k ∈ range n, b k * ((x ^ (-(k : ℝ) - β) * t ^ (-(k : ℝ) - β) : ℝ) : ℂ) * fn t +
        fn t * hn (x * t) := by
  intro fn hn
  set A : ℂ := ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ) with hA
  set B : ℂ := ∑ k ∈ range n, b k * (((x * t) ^ (-(k : ℝ) - β) : ℝ) : ℂ) with hB
  have hf : f t = A + fn t := by simp only [fn, hA]; ring
  have hh : h (x * t) = B + hn (x * t) := by simp only [hn, hB]; ring
  have hxt : ∀ k : ℕ, (x * t) ^ (-(k : ℝ) - β) = x ^ (-(k : ℝ) - β) * t ^ (-(k : ℝ) - β) :=
    fun k => Real.mul_rpow hx.le ht.le
  have hAB : A * B = ∑ j ∈ range n, ∑ k ∈ range n, a j * b k *
      ((t ^ ((j : ℝ) + α - 1 - k - β) * x ^ (-(k : ℝ) - β) : ℝ) : ℂ) := by
    rw [hA, hB, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hxt k, show (j : ℝ) + α - 1 - k - β = ((j : ℝ) + α - 1) + (-(k : ℝ) - β) by ring,
      Real.rpow_add ht]
    push_cast
    ring
  have hAh : A * hn (x * t) = ∑ j ∈ range n, a j * ((t ^ ((j : ℝ) + α - 1) : ℝ) : ℂ) *
      hn (x * t) := by rw [hA, Finset.sum_mul]
  have hBf : B * fn t = ∑ k ∈ range n, b k * ((x ^ (-(k : ℝ) - β) * t ^ (-(k : ℝ) - β) : ℝ) : ℂ) *
      fn t := by
    rw [hB, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hxt k]
  rw [hf, hh, ← hAB, ← hAh, ← hBf]
  ring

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
  sorry

end DLMF.AsymptoticApproximations
