/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.QHypergeometric.BilateralSummations
public import DLMF.QHypergeometric.Ramanujan
public import TauCeti.Analysis.Complex.Conformal.Continuation.Basic
import DLMF.QHypergeometric.BilateralParameterContinuity
import DLMF.QHypergeometric.VeryWellPoisedSums
import DLMF.QHypergeometric.BilateralContinuity
import DLMF.QHypergeometric.Convergence

/-!
# Analytic continuation of the bilateral summations (DLMF §17.8)

The product sides of the bilateral summations of DLMF §17.8 (Ramanujan's `₁ψ₁` sum 17.8.2 and
the sums 17.8.4–17.8.8 in `DLMF.QHypergeometric.BilateralSummations`) are analytic off their
zeros and continue the bilateral series analytically from their annuli of convergence.

## Main results

* `ramanujan_continues`, `bilateral_two_continues`, `bilateral_three_continues`,
  `bilateral_four_continues`, `bilateral_six_continues`, `bilateral_even_continues`.

## Implementation notes

Analytic continuation is recorded for the germs of the series using TauCeti's
`ContinuesInside` API, so a divergent `tsum` value is never confused with the continued value.
-/

public noncomputable section
open Complex Filter Finset Set MeasureTheory DLMF.QSeries
open scoped Real Topology
namespace DLMF.QHypergeometric

/-- The product side of Ramanujan's `1ψ1` sum is analytic off its zeros and continues the
bilateral series analytically from its annulus of convergence. -/
theorem ramanujan_continues {a b q z₀ : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (ha : a≠0)
    (hreg : QBilateralRegular [a] [b] q) (hz : ‖b/a‖<‖z₀‖ ∧ ‖z₀‖<1) :
    let U : Set ℂ := {z | z≠0 ∧ qPochhammerListInf [b,q/a,z,b/(a*z)] q≠0}
    AnalyticOnNhd ℂ (qRamanujanValue a b q) U ∧
    (qPsi [a] [b] q=ᶠ[𝓝 z₀] qRamanujanValue a b q) ∧
    TauCeti.ContinuesInside (qPsi [a] [b] q) U z₀ := by
  intro U
  have hP := qPochhammerInf_analytic hq
  have hAz : ∀ {f : ℂ → ℂ} {z : ℂ}, AnalyticAt ℂ f z →
      AnalyticAt ℂ (fun w => qPochhammerInf (f w) q) z :=
    fun hf => (hP _ (mem_univ _)).comp hf
  have hden : ∀ z : ℂ, z ≠ 0 →
      AnalyticAt ℂ (fun w => qPochhammerListInf [b,q/a,w,b/(a*w)] q) z := by
    intro z hz0
    simp only [qPochhammerListInf, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one]
    exact analyticAt_const.mul (analyticAt_const.mul ((hAz analyticAt_id).mul
      (hAz (analyticAt_const.div (analyticAt_const.mul analyticAt_id) (mul_ne_zero ha hz0)))))
  have hnum : ∀ z : ℂ, z ≠ 0 →
      AnalyticAt ℂ (fun w => qPochhammerListInf [q,b/a,a*w,q/(a*w)] q) z := by
    intro z hz0
    simp only [qPochhammerListInf, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one]
    exact analyticAt_const.mul (analyticAt_const.mul
      ((hAz (analyticAt_const.mul analyticAt_id)).mul (hAz (analyticAt_const.div
        (analyticAt_const.mul analyticAt_id) (mul_ne_zero ha hz0)))))
  have hF : AnalyticOnNhd ℂ (qRamanujanValue a b q) U := fun z hz =>
    (hnum z hz.1).div (hden z hz.1) hz.2
  have hUo : IsOpen U := by
    have hc : ContinuousOn (fun w => qPochhammerListInf [b,q/a,w,b/(a*w)] q) {z | z ≠ 0} :=
      fun z hz => (hden z hz).continuousAt.continuousWithinAt
    exact hc.isOpen_inter_preimage isOpen_ne isOpen_ne
  have heq : qPsi [a] [b] q=ᶠ[𝓝 z₀] qRamanujanValue a b q := by
    have hopen : IsOpen {z : ℂ | ‖b/a‖<‖z‖ ∧ ‖z‖<1} :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    filter_upwards [hopen.mem_nhds hz] with z hz'
    exact ramanujan_one_psi_one hq0 hq ha hreg hz'
  exact ⟨hF, heq, qPsi_continuesInside_of_eq hUo hF heq⟩

/-- The product side of the `2ψ2` sum, as a function of `a`, analytically continues the bilateral
series. -/
theorem bilateral_two_continues {a₀ b c q : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (ha : a₀≠0)
    (hz : ‖q*a₀‖<‖b*c‖) (hreg : QBilateralRegular [b,c] [a₀*q/b,a₀*q/c] q) :
    let U : Set ℂ := {a | a≠0 ∧ qPochhammerListInf [a*q/b,a*q/c,q/b,q/c,-a*q/(b*c)] q≠0}
    AnalyticOnNhd ℂ (fun a => qBilateralTwoValue a b c q) U ∧
    ((fun a => qPsi [b, c] [a*q/b, a*q/c] q (-a*q/(b*c)))=ᶠ[𝓝 a₀]
        (fun a => qBilateralTwoValue a b c q)) ∧
    TauCeti.ContinuesInside (fun a => qPsi [b,c] [a*q/b,a*q/c] q (-a*q/(b*c))) U a₀ := by
  intro U
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hP := qPochhammerInf_analytic hq
  have hP₂ := qPochhammerInf_analytic hQ
  have hAz : ∀ {f : ℂ → ℂ} {z : ℂ}, AnalyticAt ℂ f z →
      AnalyticAt ℂ (fun w => qPochhammerInf (f w) q) z :=
    fun hf => (hP _ (mem_univ _)).comp hf
  have hAz₂ : ∀ {f : ℂ → ℂ} {z : ℂ}, AnalyticAt ℂ f z →
      AnalyticAt ℂ (fun w => qPochhammerInf (f w) (q ^ 2)) z :=
    fun hf => (hP₂ _ (mem_univ _)).comp hf
  have hden : ∀ z : ℂ, AnalyticAt ℂ
      (fun a => qPochhammerListInf [a*q/b,a*q/c,q/b,q/c,-a*q/(b*c)] q) z := by
    intro z
    simp only [qPochhammerListInf, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    exact (hAz (by fun_prop)).mul ((hAz (by fun_prop)).mul
      (analyticAt_const.mul (analyticAt_const.mul (hAz (by fun_prop)))))
  have hnum : ∀ z : ℂ, z ≠ 0 → AnalyticAt ℂ
      (fun a => qPochhammerInf (a*q/(b*c)) q *
        qPochhammerListInf [a*q^2/b^2,a*q^2/c^2,q^2,a*q,q/a] (q^2)) z := by
    intro z hz0
    simp only [qPochhammerListInf, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    exact (hAz (by fun_prop)).mul ((hAz₂ (by fun_prop)).mul ((hAz₂ (by fun_prop)).mul
      (analyticAt_const.mul ((hAz₂ (by fun_prop)).mul
        (hAz₂ (analyticAt_const.div analyticAt_id hz0))))))
  have hF : AnalyticOnNhd ℂ (fun a => qBilateralTwoValue a b c q) U := fun z hz =>
    (hnum z hz.1).div (hden z) hz.2
  have hUo : IsOpen U := by
    have hdc : Continuous (fun a : ℂ =>
        qPochhammerListInf [a*q/b,a*q/c,q/b,q/c,-a*q/(b*c)] q) :=
      continuous_iff_continuousAt.mpr fun z => (hden z).continuousAt
    exact isOpen_ne.inter (hdc.isOpen_preimage _ isOpen_ne)
  have htB : Tendsto (fun a : ℂ => a * q / b) (𝓝 a₀) (𝓝 (a₀*q/b)) :=
    ((continuousAt_id.mul continuousAt_const).div_const b).tendsto
  have htC : Tendsto (fun a : ℂ => a * q / c) (𝓝 a₀) (𝓝 (a₀*q/c)) :=
    ((continuousAt_id.mul continuousAt_const).div_const c).tendsto
  have hopen : IsOpen {a : ℂ | ‖q*a‖ < ‖b*c‖} :=
    isOpen_lt (continuous_const.mul continuous_id).norm continuous_const
  have heq : (fun a => qPsi [b, c] [a*q/b,a*q/c] q (-a*q/(b*c))) =ᶠ[𝓝 a₀]
      (fun a => qBilateralTwoValue a b c q) := by
    filter_upwards [hopen.mem_nhds hz, isOpen_ne.mem_nhds ha,
      htB.eventually (eventually_mul_pow_ne_one_nhds hq (hreg.1 _ (by simp))),
      htC.eventually (eventually_mul_pow_ne_one_nhds hq (hreg.1 _ (by simp)))]
      with a hza ha0 hba hca
    apply bilateral_two_sum hq0 hq ha0 hza
    refine ⟨?_, hreg.2⟩
    intro t ht n
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact hba n
    · exact hca n
  exact ⟨hF, heq, (TauCeti.ContinuesInside.of_differentiableOn hUo hF.differentiableOn).congr
    heq.symm⟩

/-- The product side of the `3ψ3` sum, as a function of `d`, analytically continues the bilateral
series. -/
theorem bilateral_three_continues {b c d₀ q : ℂ} (hq0 : q≠0) (hq : ‖q‖<1)
    (hz : ‖q‖<‖b*c*d₀‖) (hreg : QBilateralRegular [b,c,d₀] [q/b,q/c,q/d₀] q) :
    let U : Set ℂ := {d | d≠0 ∧ qPochhammerListInf [q/b,q/c,q/d,q/(b*c*d)] q≠0}
    AnalyticOnNhd ℂ (fun d => qBilateralThreeValue b c d q) U ∧
    ((fun d => qPsi [b, c, d] [q/b, q/c, q/d] q (q/(b*c*d)))=ᶠ[𝓝 d₀]
        (fun d => qBilateralThreeValue b c d q)) ∧
    TauCeti.ContinuesInside (fun d => qPsi [b,c,d] [q/b,q/c,q/d] q (q/(b*c*d))) U d₀ := by
  intro U
  have hP := qPochhammerInf_analytic hq
  have hAz : ∀ {f : ℂ → ℂ} {z : ℂ}, AnalyticAt ℂ f z →
      AnalyticAt ℂ (fun w => qPochhammerInf (f w) q) z :=
    fun hf => (hP _ (mem_univ _)).comp hf
  have hbc : b*c ≠ 0 := by
    intro h; rw [h, zero_mul, norm_zero] at hz; exact (norm_nonneg _).not_gt hz
  have hd₀ : d₀ ≠ 0 := by
    rintro rfl; rw [mul_zero, norm_zero] at hz; exact (norm_nonneg _).not_gt hz
  have hden : ∀ z : ℂ, z ≠ 0 →
      AnalyticAt ℂ (fun w => qPochhammerListInf [q/b,q/c,q/w,q/(b*c*w)] q) z := by
    intro z hz0
    simp only [qPochhammerListInf, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one]
    exact analyticAt_const.mul (analyticAt_const.mul ((hAz (analyticAt_const.div analyticAt_id
      hz0)).mul (hAz (analyticAt_const.div (analyticAt_const.mul analyticAt_id)
        (mul_ne_zero hbc hz0)))))
  have hnum : ∀ z : ℂ, z ≠ 0 →
      AnalyticAt ℂ (fun w => qPochhammerListInf [q,q/(b*c),q/(b*w),q/(c*w)] q) z := by
    intro z hz0
    have hb : b ≠ 0 := left_ne_zero_of_mul hbc
    have hc : c ≠ 0 := right_ne_zero_of_mul hbc
    simp only [qPochhammerListInf, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one]
    exact analyticAt_const.mul (analyticAt_const.mul
      ((hAz (analyticAt_const.div (analyticAt_const.mul analyticAt_id) (mul_ne_zero hb hz0))).mul
        (hAz (analyticAt_const.div (analyticAt_const.mul analyticAt_id) (mul_ne_zero hc hz0)))))
  have hF : AnalyticOnNhd ℂ (fun d => qBilateralThreeValue b c d q) U := fun z hz =>
    (hnum z hz.1).div (hden z hz.1) hz.2
  have hUo : IsOpen U := by
    have hc : ContinuousOn (fun w => qPochhammerListInf [q/b,q/c,q/w,q/(b*c*w)] q) {z | z ≠ 0} :=
      fun z hz => (hden z hz).continuousAt.continuousWithinAt
    exact hc.isOpen_inter_preimage isOpen_ne isOpen_ne
  have heq : (fun d => qPsi [b, c, d] [q/b, q/c, q/d] q (q/(b*c*d)))=ᶠ[𝓝 d₀]
      (fun d => qBilateralThreeValue b c d q) := by
    have h0 : ∀ j : ℕ, q/d₀*q^j ≠ 1 := hreg.1 _ (by simp)
    have ht : Tendsto (fun d : ℂ => q/d) (𝓝 d₀) (𝓝 (q/d₀)) :=
      (continuousAt_const.div continuousAt_id hd₀).tendsto
    have hopen : IsOpen {d : ℂ | ‖q‖<‖b*c*d‖} :=
      isOpen_lt continuous_const (continuous_const.mul continuous_id).norm
    filter_upwards [hopen.mem_nhds hz, ht.eventually (eventually_mul_pow_ne_one_nhds hq h0),
      isOpen_ne.mem_nhds hd₀] with d hzd hrd hd0
    refine bilateral_three_sum hq0 hq hzd ⟨?_, ?_⟩
    · intro bi hbi n
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hbi
      rcases hbi with rfl | rfl | rfl
      · exact hreg.1 _ (by simp) n
      · exact hreg.1 _ (by simp) n
      · exact hrd n
    · intro ai hai n
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hai
      rcases hai with rfl | rfl | rfl
      · exact hreg.2 _ (by simp) n
      · exact hreg.2 _ (by simp) n
      · intro h
        apply hrd n
        rw [h, pow_succ]
        field_simp
  exact ⟨hF, heq, (TauCeti.ContinuesInside.of_differentiableOn hUo hF.differentiableOn).congr
    heq.symm⟩

/-- The product side of the `4ψ4` sum, as a function of `d`, analytically continues the bilateral
series. -/
theorem bilateral_four_continues {a b c d₀ q : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (ha : a≠0)
    (hz : ‖q*a*Complex.sqrt a‖<‖b*c*d₀‖)
    (hreg : QBilateralRegular [-q*Complex.sqrt a,b,c,d₀] [-Complex.sqrt a,a*q/b,a*q/c,a*q/d₀] q) :
    let U : Set ℂ := {d | d≠0 ∧
                        qPochhammerListInf [a*q/b, a*q/c, a*q/d, q/b, q/c, q/d,
                        q*a*Complex.sqrt a/(b*c*d)] q≠0}
    AnalyticOnNhd ℂ (fun d => qBilateralFourValue a b c d q) U ∧
    ((fun d => qPsi [-q*Complex.sqrt a, b, c, d] [-Complex.sqrt a, a*q/b, a*q/c, a*q/d] q
        (q*a*Complex.sqrt a/(b*c*d)))=ᶠ[𝓝 d₀] (fun d => qBilateralFourValue a b c d q)) ∧
    TauCeti.ContinuesInside
        (fun d => qPsi [-q*Complex.sqrt a, b, c, d] [-Complex.sqrt a, a*q/b, a*q/c, a*q/d] q
        (q*a*Complex.sqrt a/(b*c*d))) U d₀ := by
  intro U
  have hB : b*c*d₀ ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hz)
  have hbc := left_ne_zero_of_mul hB
  have hb := left_ne_zero_of_mul hbc
  have hc := right_ne_zero_of_mul hbc
  have hd₀ := right_ne_zero_of_mul hB
  have hden : ∀ z : ℂ, z ≠ 0 → AnalyticAt ℂ
      (fun d => qPochhammerListInf [a*q/b,a*q/c,a*q/d,q/b,q/c,q/d,
        q*a*sqrt a/(b*c*d)] q) z := by
    intro z hz0
    apply BilateralContinuity.analyticAt_qPochhammerListInf (l :=
      [fun _ => a*q/b,fun _ => a*q/c,fun d => a*q/d,fun _ => q/b,
        fun _ => q/c,fun d => q/d,fun d => q*a*sqrt a/(b*c*d)]) hq
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first
      | exact analyticAt_const.div (analyticAt_const.mul analyticAt_id) (mul_ne_zero hbc hz0)
      | fun_prop
  have hnum : ∀ z : ℂ, z ≠ 0 → AnalyticAt ℂ
      (fun d => qPochhammerListInf [sqrt a*sqrt q,-sqrt a*sqrt q,-sqrt a*q,
        sqrt q/sqrt a,-sqrt q/sqrt a,-q/sqrt a,a*q/(b*c),a*q/(b*d),a*q/(c*d),
        q*sqrt a/b,q*sqrt a/c,q*sqrt a/d,q] q) z := by
    intro z hz0
    apply BilateralContinuity.analyticAt_qPochhammerListInf (l :=
      [fun _ => sqrt a*sqrt q,fun _ => -sqrt a*sqrt q,fun _ => -sqrt a*q,
        fun _ => sqrt q/sqrt a,fun _ => -sqrt q/sqrt a,fun _ => -q/sqrt a,
        fun _ => a*q/(b*c),fun d => a*q/(b*d),fun d => a*q/(c*d),
        fun _ => q*sqrt a/b,fun _ => q*sqrt a/c,fun d => q*sqrt a/d,fun _ => q]) hq
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first
      | exact analyticAt_const.div (analyticAt_const.mul analyticAt_id) (mul_ne_zero hb hz0)
      | exact analyticAt_const.div (analyticAt_const.mul analyticAt_id) (mul_ne_zero hc hz0)
      | fun_prop
  have hF : AnalyticOnNhd ℂ (fun d => qBilateralFourValue a b c d q) U := fun z hz =>
    (hnum z hz.1).div (hden z hz.1) hz.2
  have hUo : IsOpen U := by
    have hdc : ContinuousOn (fun d : ℂ => qPochhammerListInf
        [a*q/b,a*q/c,a*q/d,q/b,q/c,q/d,q*a*sqrt a/(b*c*d)] q) {z | z≠0} :=
      fun z hz => (hden z hz).continuousAt.continuousWithinAt
    exact hdc.isOpen_inter_preimage isOpen_ne isOpen_ne
  have heq : (fun d => qPsi [-q*sqrt a,b,c,d] [-sqrt a,a*q/b,a*q/c,a*q/d] q
      (q*a*sqrt a/(b*c*d))) =ᶠ[𝓝 d₀] (fun d => qBilateralFourValue a b c d q) := by
    have h0 : ∀ j : ℕ, a*q/d₀*q^j ≠ 1 := hreg.1 _ (by simp)
    have h1 : ∀ j : ℕ, q/d₀*q^j ≠ 1 := by
      intro j he
      apply hreg.2 d₀ (by simp) j
      rw [pow_succ']
      field_simp at he
      linear_combination -he
    have ht0 : Tendsto (fun d : ℂ => a*q/d) (𝓝 d₀) (𝓝 (a*q/d₀)) :=
      (continuousAt_const.div continuousAt_id hd₀).tendsto
    have ht1 : Tendsto (fun d : ℂ => q/d) (𝓝 d₀) (𝓝 (q/d₀)) :=
      (continuousAt_const.div continuousAt_id hd₀).tendsto
    have hopen : IsOpen {d : ℂ | ‖q*a*sqrt a‖ < ‖b*c*d‖} :=
      isOpen_lt continuous_const (continuous_const.mul continuous_id).norm
    filter_upwards [hopen.mem_nhds hz,isOpen_ne.mem_nhds hd₀,
      ht0.eventually (eventually_mul_pow_ne_one_nhds hq h0),
      ht1.eventually (eventually_mul_pow_ne_one_nhds hq h1)] with d hzd hd0 hLd hUd
    apply bilateral_four_sum hq0 hq ha hzd
    constructor
    · intro u hu j
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl|rfl|rfl
      · exact hreg.1 _ (by simp) j
      · exact hreg.1 _ (by simp) j
      · exact hreg.1 _ (by simp) j
      · exact hLd j
    · intro u hu j
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl|rfl|rfl
      · exact hreg.2 _ (by simp) j
      · exact hreg.2 _ (by simp) j
      · exact hreg.2 _ (by simp) j
      · intro he
        apply hUd j
        rw [he,pow_succ q j]
        field_simp
  exact ⟨hF,heq,(TauCeti.ContinuesInside.of_differentiableOn hUo hF.differentiableOn).congr
    heq.symm⟩

/-- The product side of the `6ψ6` sum, as a function of `e`, analytically continues the bilateral
series. -/
theorem bilateral_six_continues {a b c d e₀ q : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (ha : a≠0)
    (hz : ‖q*a^2‖<‖b*c*d*e₀‖)
    (hreg : QBilateralRegular [q*Complex.sqrt a,-q*Complex.sqrt a,b,c,d,e₀]
      [Complex.sqrt a,-Complex.sqrt a,a*q/b,a*q/c,a*q/d,a*q/e₀] q) :
    let U : Set ℂ := {e | e≠0 ∧
                        qPochhammerListInf [a*q/b, a*q/c, a*q/d, a*q/e, q/b, q/c, q/d, q/e,
                        q*a^2/(b*c*d*e)] q≠0}
    AnalyticOnNhd ℂ (fun e => qBilateralSixValue a b c d e q) U ∧
    ((fun e => qPsi [q*Complex.sqrt a, -q*Complex.sqrt a, b, c, d, e]
        [Complex.sqrt a, -Complex.sqrt a, a*q/b, a*q/c, a*q/d, a*q/e] q (q*a^2/(b*c*d*e)))=ᶠ[𝓝 e₀]
        (fun e => qBilateralSixValue a b c d e q)) ∧
    TauCeti.ContinuesInside
        (fun e => qPsi [q*Complex.sqrt a, -q*Complex.sqrt a, b, c, d, e]
        [Complex.sqrt a, -Complex.sqrt a, a*q/b, a*q/c, a*q/d, a*q/e] q
        (q*a^2/(b*c*d*e))) U e₀ := by
  intro U
  have hB : b * c * d * e₀ ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hz)
  have hbcd := left_ne_zero_of_mul hB
  have he₀ := right_ne_zero_of_mul hB
  have hb := left_ne_zero_of_mul (left_ne_zero_of_mul hbcd)
  have hc := right_ne_zero_of_mul (left_ne_zero_of_mul hbcd)
  have hd := right_ne_zero_of_mul hbcd
  have hP := qPochhammerInf_analytic hq
  have hAz : ∀ {f : ℂ → ℂ} {z : ℂ}, AnalyticAt ℂ f z →
      AnalyticAt ℂ (fun w => qPochhammerInf (f w) q) z :=
    fun hf => (hP _ (mem_univ _)).comp hf
  have hden : ∀ z : ℂ, z ≠ 0 → AnalyticAt ℂ
      (fun e => qPochhammerListInf [a * q / b, a * q / c, a * q / d, a * q / e,
        q / b, q / c, q / d, q / e, q * a ^ 2 / (b * c * d * e)] q) z := by
    intro z hz0
    simp only [qPochhammerListInf, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    exact analyticAt_const.mul (analyticAt_const.mul (analyticAt_const.mul
      ((hAz (analyticAt_const.div analyticAt_id hz0)).mul
        (analyticAt_const.mul (analyticAt_const.mul (analyticAt_const.mul
          ((hAz (analyticAt_const.div analyticAt_id hz0)).mul
            (hAz (analyticAt_const.div (analyticAt_const.mul analyticAt_id)
              (mul_ne_zero hbcd hz0))))))))))
  have hnum : ∀ z : ℂ, z ≠ 0 → AnalyticAt ℂ
      (fun e => qPochhammerListInf [a * q, a * q / (b * c), a * q / (b * d),
        a * q / (b * e), a * q / (c * d), a * q / (c * e), a * q / (d * e), q, q / a] q) z := by
    intro z hz0
    simp only [qPochhammerListInf, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    exact analyticAt_const.mul (analyticAt_const.mul (analyticAt_const.mul
      ((hAz (analyticAt_const.div (analyticAt_const.mul analyticAt_id)
        (mul_ne_zero hb hz0))).mul
        (analyticAt_const.mul ((hAz (analyticAt_const.div
          (analyticAt_const.mul analyticAt_id) (mul_ne_zero hc hz0))).mul
          ((hAz (analyticAt_const.div (analyticAt_const.mul analyticAt_id)
            (mul_ne_zero hd hz0))).mul (analyticAt_const.mul analyticAt_const)))))))
  have hF : AnalyticOnNhd ℂ (fun e => qBilateralSixValue a b c d e q) U := fun z hz =>
    (hnum z hz.1).div (hden z hz.1) hz.2
  have hUo : IsOpen U := by
    have hdc : ContinuousOn (fun e : ℂ => qPochhammerListInf
        [a * q / b, a * q / c, a * q / d, a * q / e,
          q / b, q / c, q / d, q / e, q * a ^ 2 / (b * c * d * e)] q) {z | z ≠ 0} :=
      fun z hz => (hden z hz).continuousAt.continuousWithinAt
    exact hdc.isOpen_inter_preimage isOpen_ne isOpen_ne
  have heq : (fun e => qPsi [q * Complex.sqrt a, -q * Complex.sqrt a, b, c, d, e]
      [Complex.sqrt a, -Complex.sqrt a, a * q / b, a * q / c, a * q / d, a * q / e]
      q (q * a ^ 2 / (b * c * d * e))) =ᶠ[𝓝 e₀] (fun e => qBilateralSixValue a b c d e q) := by
    have h0 : ∀ j : ℕ, a * q / e₀ * q ^ j ≠ 1 := hreg.1 _ (by simp)
    have h1 : ∀ j : ℕ, q / e₀ * q ^ j ≠ 1 := by
      intro j he
      apply hreg.2 e₀ (by simp) j
      rw [pow_succ']
      field_simp at he
      linear_combination -he
    have ht0 : Tendsto (fun e : ℂ => a * q / e) (𝓝 e₀) (𝓝 (a * q / e₀)) :=
      (continuousAt_const.div continuousAt_id he₀).tendsto
    have ht1 : Tendsto (fun e : ℂ => q / e) (𝓝 e₀) (𝓝 (q / e₀)) :=
      (continuousAt_const.div continuousAt_id he₀).tendsto
    have hopen : IsOpen {e : ℂ | ‖q * a ^ 2‖ < ‖b * c * d * e‖} :=
      isOpen_lt continuous_const (continuous_const.mul continuous_id).norm
    filter_upwards [hopen.mem_nhds hz, isOpen_ne.mem_nhds he₀,
      ht0.eventually (eventually_mul_pow_ne_one_nhds hq h0),
      ht1.eventually (eventually_mul_pow_ne_one_nhds hq h1)] with e hze he0 hLe hUe
    apply bilateral_six_sum hq0 hq ha hze
    constructor
    · intro u hu j
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hreg.1 _ (by simp) j
      · exact hreg.1 _ (by simp) j
      · exact hreg.1 _ (by simp) j
      · exact hreg.1 _ (by simp) j
      · exact hreg.1 _ (by simp) j
      · exact hLe j
    · intro u hu j
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hreg.2 _ (by simp) j
      · exact hreg.2 _ (by simp) j
      · exact hreg.2 _ (by simp) j
      · exact hreg.2 _ (by simp) j
      · exact hreg.2 _ (by simp) j
      · intro he
        apply hUe j
        rw [he, pow_succ q j]
        field_simp
  exact ⟨hF, heq, (TauCeti.ContinuesInside.of_differentiableOn hUo hF.differentiableOn).congr
    heq.symm⟩

/-- The product side of the base-`q²` bilateral sum, as a function of `c`, analytically continues
the bilateral series. -/
theorem bilateral_even_continues {b c₀ q : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (hb : b≠0) (hc : c₀≠0)
    (hz : ‖c₀/b^2‖<1) (hreg : QBilateralRegular [b^2,b^2/c₀] [q,c₀*q] (q^2)) :
    let U : Set ℂ := {c | qPochhammerListInf [c*q,c*q^2/b^2,q^2/b^2,c/b^2] (q^2)≠0}
    AnalyticOnNhd ℂ (fun c => qBilateralEvenValue b c q) U ∧
    ((fun c => qPsi [b^2, b^2/c] [q, c*q] (q^2) (c*q^2/b^2))=ᶠ[𝓝 c₀]
        (fun c => qBilateralEvenValue b c q)) ∧
    TauCeti.ContinuesInside (fun c => qPsi [b^2,b^2/c] [q,c*q] (q^2) (c*q^2/b^2)) U c₀ := by
  dsimp only
  let U : Set ℂ := {c | qPochhammerListInf [c*q,c*q^2/b^2,q^2/b^2,c/b^2] (q^2)≠0}
  have hQ0 := pow_ne_zero 2 hq0
  have hQ : ‖q^2‖<1 := by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  let N : List (ℂ → ℂ) := [fun _ => q^2,fun _ => q/b^2,fun t => t*q/b^2]
  let D : List (ℂ → ℂ) := [fun t => t*q,fun t => t*q^2/b^2,fun _ => q^2/b^2,fun t => t/b^2]
  have haN (x : ℂ) : ∀ f∈N,AnalyticAt ℂ f x := by
    intro f hf
    simp only [N,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · exact analyticAt_const
    · exact analyticAt_const
    · exact (analyticAt_id.mul analyticAt_const).div_const
  have haD (x : ℂ) : ∀ f∈D,AnalyticAt ℂ f x := by
    intro f hf
    simp only [D,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact analyticAt_id.mul analyticAt_const
    · exact (analyticAt_id.mul analyticAt_const).div_const
    · exact analyticAt_const
    · exact analyticAt_id.div_const
  have hN (x : ℂ) := BilateralContinuity.analyticAt_qPochhammerListInf hQ (haN x)
  have hD (x : ℂ) := BilateralContinuity.analyticAt_qPochhammerListInf hQ (haD x)
  have hF : AnalyticOnNhd ℂ (fun c => qBilateralEvenValue b c q) U := by
    intro x hx
    have hS : AnalyticAt ℂ (fun t : ℂ => t*sqrt q/b) x :=
      (analyticAt_id.mul analyticAt_const).div_const
    have hSm : AnalyticAt ℂ (fun t : ℂ => -t*sqrt q/b) x :=
      (analyticAt_id.neg.mul analyticAt_const).div_const
    have hI := ((qPochhammerInf_analytic hq) _ (mem_univ _)).comp hS
    have hIm := ((qPochhammerInf_analytic hq) _ (mem_univ _)).comp hSm
    have hden : (2:ℂ)*qPochhammerListInf (D.map fun f => f x) (q^2)≠0 := by
      apply mul_ne_zero (by norm_num)
      simpa only [U,Set.mem_ofPred_eq,D,List.map_cons,List.map_nil] using hx
    simpa only [qBilateralEvenValue,N,D,List.map_cons,List.map_nil,Pi.mul_def,Pi.add_def,
      Pi.div_def,Function.comp_def] using
      (((hN x).div (analyticAt_const.mul (hD x)) hden).mul
        ((analyticAt_const.mul hI).add (analyticAt_const.mul hIm)))
  have hUo : IsOpen U := by
    have hDC : Continuous (fun x => qPochhammerListInf (D.map fun f => f x) (q^2)) :=
      continuous_iff_continuousAt.mpr (fun x => (hD x).continuousAt)
    simpa only [U,D,List.map_cons,List.map_nil] using isOpen_ne_fun hDC continuous_const
  have heq : (fun c => qPsi [b^2,b^2/c] [q,c*q] (q^2) (c*q^2/b^2))=ᶠ[𝓝 c₀]
      (fun c => qBilateralEvenValue b c q) := by
    have hBR := BilateralContinuity.eventually_qBilateralRegular_two (a := fun _ : ℂ => b^2)
      (b := fun t : ℂ => b^2/t) (c := fun _ : ℂ => q) (d := fun t : ℂ => t*q)
      hQ0 hQ continuousAt_const (continuousAt_const.div₀ continuousAt_id hc)
      continuousAt_const (continuousAt_id.mul_const _) (pow_ne_zero 2 hb)
      (div_ne_zero (pow_ne_zero 2 hb) hc) hreg
    have hZ : ∀ᶠ c : ℂ in 𝓝 c₀,‖c/b^2‖<1 :=
      ((continuous_id.div_const (b^2)).norm.continuousAt).eventually_lt_const hz
    have hne : ∀ᶠ c : ℂ in 𝓝 c₀,c≠0 := continuousAt_id.eventually_ne hc
    filter_upwards [hBR,hZ,hne] with c hBc hZc hc0
    exact bilateral_even_sum hq0 hq hb hc0 hZc hBc
  exact ⟨hF, heq,
    (TauCeti.ContinuesInside.of_differentiableOn hUo hF.differentiableOn).congr heq.symm⟩

end DLMF.QHypergeometric
