/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.Singularities
import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Meromorphic.Basic
import TauCeti.Analysis.Contour.PolarPart.PartialFraction

/-!
# Singularities of rational second-order Fuchsian equations

At most regular singular points of second-order equations with rational partial-fraction
coefficients, the reciprocal coefficients at infinity, and the Fuchs relation (Kristensson,
*Second Order Differential Equations*, Chapter 3).

## Main definitions

* `LinearODEFuchsian`: a scalar linear differential equation is Fuchsian on the Riemann sphere
  if all finite points and infinity are at most regular.

## Main results

* `linearODEFuchsian_iff`: the pointwise regularity characterization of a Fuchsian equation.
* `linearODEAtMostRegularAt_partial_fractions`: partial-fraction coefficients are at most
  regular at all finite points (Kristensson, Theorem 3.1).
* `linearODEAtMostRegularAtInfinity_partial_fractions_iff`: infinity is at most regular iff the
  simple-pole residues of the zeroth-order coefficient sum to zero (Kristensson, Theorem 3.1).
* `linearODEOrdinaryAtInfinity_partial_fractions_iff`: the four moment constraints
  characterizing ordinary infinity (Kristensson, Theorem 3.2).
* `fuchs_relation_of_infinity_indicial`: the Fuchs relation for the finite exponent pairs and
  the exponent pair at infinity (Kristensson, Theorem 3.1 and Comment 3.1).
* `linearODEReciprocalCoeff_two`: the normalized reciprocal coefficients of a second-order
  equation away from zero.
-/

@[expose] public section

open Asymptotics Filter Set
open scoped Topology BigOperators

noncomputable section

namespace Complex

/-- An ordinary coefficient germ remains analytic after multiplication by its regular weight. -/
theorem LinearODEOrdinaryAt.atMostRegular {n : ℕ} {c : Fin n → ℂ → ℂ} {a : ℂ}
    (h : LinearODEOrdinaryAt c a) : LinearODEAtMostRegularAt c a := by
  intro j
  obtain ⟨g, hg, he⟩ := h j
  refine ⟨fun z => (z - a) ^ (n - j.val) * g z,
    ((analyticAt_id.sub analyticAt_const).pow _).mul hg, ?_⟩
  filter_upwards [he] with z hz
  rw [hz]

/-- A nonzero negative-power principal part cannot agree with a continuous germ.
The conclusion applies over any nontrivially normed field. -/
theorem _root_.ContinuousAt.eq_zero_of_eventuallyEq_const_div_sub_pow
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {g : 𝕜 → 𝕜} {a c : 𝕜} {m : ℕ} (hg : ContinuousAt g a) (hm : 0 < m)
    (he : (fun z => c / (z - a) ^ m) =ᶠ[𝓝[≠] a] g) : c = 0 := by
  have ht : Tendsto (fun z => (z - a) ^ m * g z) (𝓝 a) (𝓝 0) := by
    have hc : ContinuousAt (fun z : 𝕜 => (z - a) ^ m * g z) a :=
      ((continuousAt_id.sub_const a).pow m).mul hg
    simpa only [sub_self, zero_pow (Nat.ne_of_gt hm), zero_mul] using hc.tendsto
  have he' : (fun _ : 𝕜 => c) =ᶠ[𝓝[≠] a] (fun z => (z - a) ^ m * g z) := by
    filter_upwards [he, self_mem_nhdsWithin] with z hz hza
    rw [← hz]
    field_simp [sub_ne_zero.mpr hza]
  exact tendsto_nhds_unique tendsto_const_nhds
    ((ht.mono_left nhdsWithin_le_nhds).congr' he'.symm)

/-- Every coefficient of a finite negative-power principal part vanishes if it agrees
with a continuous germ. The index starts at the simple pole and allows the empty sum. -/
theorem _root_.ContinuousAt.coefficient_eq_zero_of_eventuallyEq_sum_div_pow
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {n : ℕ} {g : 𝕜 → 𝕜} {a : 𝕜} (hg : ContinuousAt g a) (c : Fin n → 𝕜)
    (he : (fun z => ∑ j, c j / (z - a) ^ (j.val + 1)) =ᶠ[𝓝[≠] a] g) :
    ∀ j, c j = 0 := by
  induction n with
  | zero => intro j; exact Fin.elim0 j
  | succ n ih =>
    let h := fun z => (z - a) ^ n * g z -
      ∑ j : Fin n, c j.castSucc * (z - a) ^ (n - (j.val + 1))
    have hh : ContinuousAt h a := by
      have hs : Continuous (fun z : 𝕜 =>
          ∑ j : Fin n, c j.castSucc * (z - a) ^ (n - (j.val + 1))) := by fun_prop
      exact (((continuousAt_id.sub_const a).pow n).mul hg).sub hs.continuousAt
    have hlast : c (Fin.last n) = 0 := by
      apply ContinuousAt.eq_zero_of_eventuallyEq_const_div_sub_pow hh (by norm_num : 0 < 1)
      filter_upwards [he, self_mem_nhdsWithin] with z hz hza
      have hza' : z - a ≠ 0 := sub_ne_zero.mpr hza
      dsimp only [h]
      rw [← hz, Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
      have heach (j : Fin n) : (z - a) ^ n * (c j.castSucc / (z - a) ^ (j.val + 1)) =
          c j.castSucc * (z - a) ^ (n - (j.val + 1)) := by
        rw [pow_sub₀ _ hza' (by omega)]
        ring
      simp only [Fin.val_castSucc]
      simp_rw [heach]
      simp only [Fin.val_last]
      have hcancel : (z - a) ^ n * (c (Fin.last n) / (z - a) ^ (n + 1)) =
          c (Fin.last n) / (z - a) := by
        rw [pow_succ]
        field_simp [hza']
      rw [hcancel]
      simp only [pow_one]
      ring
    have he' : (fun z => ∑ j : Fin n, c j.castSucc / (z - a) ^ (j.val + 1))
        =ᶠ[𝓝[≠] a] g := by
      filter_upwards [he] with z hz
      simpa only [Fin.sum_univ_castSucc, hlast, zero_div, add_zero, Fin.val_castSucc] using hz
    have hsmall := ih (fun j => c j.castSucc) he'
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact hlast
    · exact hsmall i

/-- The three normalized-monomial jets of a second-order equation under inversion.
The coordinate is nonzero, so every derivative is evaluated at an ordinary inverse point. -/
theorem linearODEReciprocalRaw_two (p q : ℂ → ℂ) {u : ℂ} (hu : u ≠ 0) :
    linearODEReciprocalRaw ![q, p] 0 u = q u⁻¹ ∧
    linearODEReciprocalRaw ![q, p] 1 u = 2 * u ^ 3 - p u⁻¹ * u ^ 2 ∧
    linearODEReciprocalRaw ![q, p] 2 u = u ^ 4 := by
  have hinv {z : ℂ} (hz : z ≠ 0) := hasDerivAt_inv hz
  have hinv2 {z : ℂ} (hz : z ≠ 0) :
      HasDerivAt (fun z : ℂ => -(z ^ 2)⁻¹) (2 * (z ^ 3)⁻¹) z := by
    convert (((hasDerivAt_id z).pow 2).inv (pow_ne_zero _ hz)).neg using 1
    · rfl
    · dsimp only [Pi.pow_apply, id_eq]
      field_simp [hz]
      ring
  have hfirst (v : ℂ) {z : ℂ} (hz : z ≠ 0) :
      HasDerivAt (fun z : ℂ => z⁻¹ - v) (-(z ^ 2)⁻¹) z := (hinv hz).sub_const v
  have hsecond (v : ℂ) {z : ℂ} (hz : z ≠ 0) :
      HasDerivAt (deriv (fun z : ℂ => z⁻¹ - v)) (2 * (z ^ 3)⁻¹) z := by
    apply (hinv2 hz).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hz] with w hw using (hfirst v hw).deriv
  have hsqfirst (v : ℂ) {z : ℂ} (hz : z ≠ 0) :
      HasDerivAt (fun z : ℂ => (z⁻¹ - v) ^ 2 / 2)
        ((z⁻¹ - v) * (-(z ^ 2)⁻¹)) z := by
    convert ((hfirst v hz).pow 2).div_const 2 using 1
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hsqsecond (v : ℂ) {z : ℂ} (hz : z ≠ 0) :
      HasDerivAt (deriv (fun z : ℂ => (z⁻¹ - v) ^ 2 / 2))
        ((-(z ^ 2)⁻¹) ^ 2 + (z⁻¹ - v) * (2 * (z ^ 3)⁻¹)) z := by
    have h := (hfirst v hz).mul (hinv2 hz)
    have h' : HasDerivAt (fun w : ℂ => (w⁻¹ - v) * (-(w ^ 2)⁻¹))
        ((-(z ^ 2)⁻¹) ^ 2 + (z⁻¹ - v) * (2 * (z ^ 3)⁻¹)) z := by
      convert h using 1
      ring
    apply h'.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hz] with w hw using (hsqfirst v hw).deriv
  have h1 := (hfirst u (inv_ne_zero hu)).deriv
  have h2 := (hsecond u (inv_ne_zero hu)).deriv
  have hs1 := (hsqfirst u (inv_ne_zero hu)).deriv
  have hs2 := (hsqsecond u (inv_ne_zero hu)).deriv
  simp only [inv_inv, sub_self, zero_mul, add_zero, inv_pow, neg_sq] at h1 h2 hs1 hs2
  constructor
  · simp [linearODEReciprocalRaw, linearODEValue, iteratedDeriv_succ,
      iteratedDeriv_zero, Fin.sum_univ_two]
  constructor
  · simp only [linearODEReciprocalRaw, linearODEValue, Nat.factorial_one, Nat.cast_one,
      pow_one, div_one, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      iteratedDeriv_succ, iteratedDeriv_zero, h1, h2, inv_inv, sub_self, mul_zero,
      zero_add]
    ring
  · simp only [linearODEReciprocalRaw, linearODEValue, Nat.factorial_two,
      Nat.cast_ofNat, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      iteratedDeriv_succ, iteratedDeriv_zero, hs1, hs2, inv_inv, sub_self, mul_zero, add_zero]
    ring

/-- The two normalized reciprocal coefficients of a second-order equation away from zero. -/
theorem linearODEReciprocalCoeff_two (p q : ℂ → ℂ) {u : ℂ} (hu : u ≠ 0) :
    linearODEReciprocalCoeff ![q, p] 0 u = q u⁻¹ / u ^ 4 ∧
    linearODEReciprocalCoeff ![q, p] 1 u = 2 / u - p u⁻¹ / u ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := linearODEReciprocalRaw_two p q hu
  constructor
  · exact congrArg₂ (· / ·) h0 h2
  · simp only [linearODEReciprocalCoeff, Fin.val_one, h1, h2]
    field_simp [hu]

/-- The ratio `(z-z₀)/(z-a)` has an analytic extension at `z₀`, equal to one when
`a=z₀` and zero otherwise. -/
theorem exists_analyticAt_sub_div_sub (a z₀ : ℂ) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R z₀ ∧
      (fun z => (z - z₀) / (z - a)) =ᶠ[𝓝[≠] z₀] R ∧
      R z₀ = if a = z₀ then 1 else 0 := by
  by_cases h : a = z₀
  · subst a
    refine ⟨fun _ => 1, analyticAt_const, ?_, by simp⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact div_self (sub_ne_zero.mpr hz)
  · refine ⟨fun z => (z - z₀) / (z - a), ?_, EventuallyEq.rfl, by simp [h]⟩
    have hnum : AnalyticAt ℂ (fun z : ℂ => z - z₀) z₀ :=
      analyticAt_id.sub analyticAt_const
    have hden : AnalyticAt ℂ (fun z : ℂ => z - a) z₀ :=
      analyticAt_id.sub analyticAt_const
    exact hnum.div hden (sub_ne_zero.mpr (Ne.symm h))

/-- Weighted partial fractions extend analytically at a finite point. Their values
are the sums of the residues of coincident simple poles and of the leading
coefficients of coincident double poles. -/
theorem exists_analytic_weighted_partial_fractions {ι : Type*} [Fintype ι]
    (a b c d : ι → ℂ) (z₀ : ℂ) :
    ∃ P Q : ℂ → ℂ, AnalyticAt ℂ P z₀ ∧ AnalyticAt ℂ Q z₀ ∧
      (fun z => (z - z₀) * ∑ j, b j / (z - a j)) =ᶠ[𝓝[≠] z₀] P ∧
      (fun z => (z - z₀) ^ 2 *
        ((∑ j, c j / (z - a j) ^ 2) + ∑ j, d j / (z - a j))) =ᶠ[𝓝[≠] z₀] Q ∧
      P z₀ = (∑ j, if a j = z₀ then b j else 0) ∧
      Q z₀ = (∑ j, if a j = z₀ then c j else 0) := by
  choose R hR heq hval using fun j => exists_analyticAt_sub_div_sub (a j) z₀
  have he : ∀ᶠ z in 𝓝[≠] z₀, ∀ j, (z - z₀) / (z - a j) = R j z :=
    eventually_all.mpr heq
  refine ⟨fun z => ∑ j, b j * R j z,
    fun z => (∑ j, c j * R j z ^ 2) + ∑ j, d j * (z - z₀) * R j z,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.analyticAt_fun_sum Finset.univ fun j _ => analyticAt_const.mul (hR j)
  · exact (Finset.analyticAt_fun_sum Finset.univ fun j _ =>
      analyticAt_const.mul ((hR j).pow 2)).add
      (Finset.analyticAt_fun_sum Finset.univ fun j _ => (analyticAt_const.mul
        (analyticAt_id.sub analyticAt_const)).mul (hR j))
  · filter_upwards [he] with z hz
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hz j]
    ring
  · filter_upwards [he] with z hz
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro j _
    · rw [← hz j]; simp only [div_eq_mul_inv, ← inv_pow]; ring
    · rw [← hz j]; simp only [div_eq_mul_inv]; ring
  · apply Finset.sum_congr rfl
    intro j _
    rw [hval]
    split_ifs <;> simp
  · simp only [sub_self, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    apply Finset.sum_congr rfl
    intro j _
    rw [hval]
    split_ifs <;> simp

/-- The weighted reciprocal coefficients split into analytic germs and the simple-pole
residue given by the sum of the original simple-pole coefficients. -/
theorem exists_analytic_reciprocal_partial_fractions_with_residue
    {ι : Type*} [Fintype ι]
    (a b c d : ι → ℂ) :
    ∃ P Q : ℂ → ℂ, AnalyticAt ℂ P 0 ∧ AnalyticAt ℂ Q 0 ∧
      (fun u => 2 - (∑ j, b j / (u⁻¹ - a j)) / u) =ᶠ[𝓝[≠] 0] P ∧
      (fun u => ((∑ j, c j / (u⁻¹ - a j) ^ 2) + ∑ j, d j / (u⁻¹ - a j)) / u ^ 2)
        =ᶠ[𝓝[≠] 0] (fun u => Q u + (∑ j, d j) / u) ∧
      P 0 = 2 - ∑ j, b j ∧ Q 0 = (∑ j, c j) + ∑ j, a j * d j := by
  let P := fun u : ℂ => 2 - ∑ j, b j / (1 - a j * u)
  let Q := fun u : ℂ => (∑ j, c j / (1 - a j * u) ^ 2) +
    ∑ j, a j * d j / (1 - a j * u)
  have he : ∀ᶠ u : ℂ in 𝓝[≠] 0, u ≠ 0 ∧ ∀ j, 1 - a j * u ≠ 0 := by
    have hj (j : ι) : ∀ᶠ u : ℂ in 𝓝 0, 1 - a j * u ≠ 0 := by
      have h : ContinuousAt (fun u : ℂ => 1 - a j * u) 0 := by fun_prop
      exact h.tendsto.eventually_ne (by simp)
    filter_upwards [self_mem_nhdsWithin,
      ((eventually_all.mpr hj).filter_mono nhdsWithin_le_nhds)] with u hu hu'
    exact ⟨hu, hu'⟩
  have hlin (j : ι) : AnalyticAt ℂ (fun u : ℂ => 1 - a j * u) 0 := by fun_prop
  have hzero (j : ι) : (1 - a j * (0 : ℂ)) ≠ 0 := by simp
  have hdiv (j : ι) (v : ℂ) : AnalyticAt ℂ (fun u : ℂ => v / (1 - a j * u)) 0 :=
    (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => v) 0).div (hlin j) (hzero j)
  have hdivsq (j : ι) (v : ℂ) : AnalyticAt ℂ
      (fun u : ℂ => v / (1 - a j * u) ^ 2) 0 :=
    (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => v) 0).div
      ((hlin j).pow 2) (pow_ne_zero 2 (hzero j))
  have hP : AnalyticAt ℂ P 0 := by
    dsimp only [P]
    exact (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (2 : ℂ)) 0).sub
      (Finset.analyticAt_fun_sum Finset.univ fun j _ => hdiv j (b j))
  have hQ : AnalyticAt ℂ Q 0 := by
    dsimp only [Q]
    exact (Finset.analyticAt_fun_sum Finset.univ fun j _ => hdivsq j (c j)).add
      (Finset.analyticAt_fun_sum Finset.univ fun j _ => hdiv j (a j * d j))
  refine ⟨P, Q, hP, hQ, ?_, ?_, ?_, ?_⟩
  · filter_upwards [he] with u hu
    dsimp only [P]
    rw [Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    field_simp [hu.1, hu.2 j]
  · filter_upwards [he] with u hu
    have hfirst : (∑ j, c j / (u⁻¹ - a j) ^ 2) / u ^ 2 =
        ∑ j, c j / (1 - a j * u) ^ 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      field_simp [hu.1, hu.2 j]
    have hsecond : (∑ j, d j / (u⁻¹ - a j)) / u ^ 2 =
        (∑ j, d j) / u + ∑ j, a j * d j / (1 - a j * u) := by
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have hd : 1 - u * a j ≠ 0 := by simpa only [mul_comm] using hu.2 j
      field_simp [hu.1, hu.2 j, hd]
      ring
    rw [add_div, hfirst, hsecond]
    dsimp only [Q]
    ring
  · simp [P]
  · simp [Q]

/-- A scalar linear differential equation is Fuchsian on the Riemann sphere if
all finite points and infinity are at most regular. Ordinary points are included.
Kristensson, Chapter 3, §3.1, pp. 29–31. -/
def LinearODEFuchsian {n : ℕ} (c : Fin n → ℂ → ℂ) : Prop :=
  (∀ z : ℂ, LinearODEAtMostRegularAt c z) ∧ LinearODEAtMostRegularAtInfinity c

/-- The pointwise regularity characterization of a Fuchsian equation. -/
theorem linearODEFuchsian_iff {n : ℕ} (c : Fin n → ℂ → ℂ) :
    LinearODEFuchsian c ↔
      (∀ z : ℂ, LinearODEAtMostRegularAt c z) ∧ LinearODEAtMostRegularAtInfinity c :=
  Iff.rfl

/-- Construct Fuchsian data from regularity at every finite point and infinity. -/
theorem LinearODEFuchsian.mk {n : ℕ} {c : Fin n → ℂ → ℂ}
    (hfinite : ∀ z : ℂ, LinearODEAtMostRegularAt c z)
    (hinfty : LinearODEAtMostRegularAtInfinity c) : LinearODEFuchsian c := ⟨hfinite, hinfty⟩

/-- A Fuchsian equation is at most regular at each finite point. -/
theorem LinearODEFuchsian.at {n : ℕ} {c : Fin n → ℂ → ℂ}
    (h : LinearODEFuchsian c) (z : ℂ) : LinearODEAtMostRegularAt c z := h.1 z

/-- A Fuchsian equation is at most regular at infinity. -/
theorem LinearODEFuchsian.atInfinity {n : ℕ} {c : Fin n → ℂ → ℂ}
    (h : LinearODEFuchsian c) : LinearODEAtMostRegularAtInfinity c := h.2

/-- Kristensson, Theorem 3.1, pp. 31–32: the partial-fraction coefficients have at
most regular singularities at all finite points, including removable marked points. -/
theorem linearODEAtMostRegularAt_partial_fractions {n : ℕ}
    (a α β f : Fin n → ℂ) (z₀ : ℂ) :
    LinearODEAtMostRegularAt
      ![fun z => (∑ j, α j * β j / (z - a j) ^ 2) + ∑ j, f j / (z - a j),
        fun z => ∑ j, (1 - α j - β j) / (z - a j)] z₀ := by
  obtain ⟨P, Q, hP, hQ, heP, heQ, _⟩ :=
    exists_analytic_weighted_partial_fractions a (fun j => 1 - α j - β j)
      (fun j => α j * β j) f z₀
  intro k
  have hk : k = 0 ∨ k = 1 := by
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hk with rfl | rfl
  · exact ⟨Q, hQ, by simpa using heQ⟩
  · exact ⟨P, hP, by simpa using heP⟩

/-- Kristensson, Theorem 3.1, p. 32: infinity is at most regular precisely when the
sum of the simple-pole residues of the zeroth-order coefficient vanishes. -/
theorem linearODEAtMostRegularAtInfinity_partial_fractions_iff {n : ℕ}
    (a α β f : Fin n → ℂ) :
    LinearODEAtMostRegularAtInfinity
      ![fun z => (∑ j, α j * β j / (z - a j) ^ 2) + ∑ j, f j / (z - a j),
        fun z => ∑ j, (1 - α j - β j) / (z - a j)] ↔ ∑ j, f j = 0 := by
  let p := fun z => ∑ j, (1 - α j - β j) / (z - a j)
  let q := fun z => (∑ j, α j * β j / (z - a j) ^ 2) + ∑ j, f j / (z - a j)
  constructor
  · intro h
    obtain ⟨P, Q, hP, hQ, heP, heQ, _⟩ :=
      exists_analytic_reciprocal_partial_fractions_with_residue a
        (fun j => 1 - α j - β j) (fun j => α j * β j) f
    obtain ⟨g, hg, he⟩ := h 0
    have he' : (fun u : ℂ => u ^ 2 * linearODEReciprocalCoeff ![q, p] 0 u)
        =ᶠ[𝓝[≠] 0] g := by simpa only [sub_zero, Fin.val_zero, Nat.sub_zero, q, p] using he
    apply ContinuousAt.eq_zero_of_eventuallyEq_const_div_sub_pow
      (hg.continuousAt.sub hQ.continuousAt) (by norm_num : 0 < 1)
    filter_upwards [self_mem_nhdsWithin, he', heQ] with u hu hgu hQu
    simp only [sub_zero, pow_one]
    have hcoef := (linearODEReciprocalCoeff_two p q hu).1
    have hcancel (v : ℂ) : u ^ 2 * (v / u ^ 4) = v / u ^ 2 := by field_simp [hu]
    rw [hcoef, hcancel] at hgu
    dsimp only [q] at hgu
    dsimp only [Pi.sub_apply]
    rw [← hgu, hQu]
    ring
  · intro hf
    obtain ⟨P, Q, hP, hQ, heP, heQ', _⟩ :=
      exists_analytic_reciprocal_partial_fractions_with_residue a
        (fun j => 1 - α j - β j) (fun j => α j * β j) f
    have heQ : (fun u => ((∑ j, α j * β j / (u⁻¹ - a j) ^ 2) +
        ∑ j, f j / (u⁻¹ - a j)) / u ^ 2) =ᶠ[𝓝[≠] 0] Q := by
      simpa only [hf, zero_div, add_zero] using heQ'
    intro j
    have hj : j = 0 ∨ j = 1 := by
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hj with rfl | rfl
    · refine ⟨Q, hQ, ?_⟩
      filter_upwards [self_mem_nhdsWithin, heQ] with u hu hQu
      have hcoef := (linearODEReciprocalCoeff_two p q hu).1
      have hcancel (v : ℂ) : u ^ 2 * (v / u ^ 4) = v / u ^ 2 := by field_simp [hu]
      simpa only [sub_zero, Fin.val_zero, Nat.sub_zero, hcoef, hcancel, q, p] using hQu
    · refine ⟨P, hP, ?_⟩
      filter_upwards [self_mem_nhdsWithin, heP] with u hu hPu
      have hcoef := (linearODEReciprocalCoeff_two p q hu).2
      have hu' : u ≠ 0 := hu
      have hcancel (v : ℂ) : u * (2 / u - v / u ^ 2) = 2 - v / u := by
        field_simp [hu']
      have hweight : ((Nat.succ 0).succ - (1 : ℕ)) = 1 := by decide
      simpa only [sub_zero, Fin.val_one, hweight, pow_one, hcoef, hcancel, q, p] using hPu

/-- The reciprocal coefficients of finite simple and double partial fractions split
into analytic germs and their first three negative-power moments. -/
theorem exists_analytic_reciprocal_principal_parts {ι : Type*} [Fintype ι] (a b c d : ι → ℂ) :
    ∃ P Q : ℂ → ℂ, AnalyticAt ℂ P 0 ∧ AnalyticAt ℂ Q 0 ∧
      (fun u => 2 / u - (∑ j, b j / (u⁻¹ - a j)) / u ^ 2)
        =ᶠ[𝓝[≠] 0] (fun u => P u + (2 - ∑ j, b j) / u) ∧
      (fun u => ((∑ j, c j / (u⁻¹ - a j) ^ 2) + ∑ j, d j / (u⁻¹ - a j)) / u ^ 4)
        =ᶠ[𝓝[≠] 0] (fun u => Q u + (∑ j, d j) / u ^ 3 +
          ((∑ j, c j) + ∑ j, a j * d j) / u ^ 2 +
          (2 * (∑ j, a j * c j) + ∑ j, a j ^ 2 * d j) / u) := by
  let P := fun u : ℂ => -(∑ j, a j * b j / (1 - a j * u))
  let Q := fun u : ℂ => (∑ j, a j ^ 2 * c j * (3 - 2 * a j * u) /
    (1 - a j * u) ^ 2) + ∑ j, a j ^ 3 * d j / (1 - a j * u)
  have hlin (j : ι) : AnalyticAt ℂ (fun u : ℂ => 1 - a j * u) 0 := by fun_prop
  have hzero (j : ι) : (1 - a j * (0 : ℂ)) ≠ 0 := by simp
  have hfrac (j : ι) (v : ℂ) : AnalyticAt ℂ (fun u : ℂ => v / (1 - a j * u)) 0 :=
    (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => v) 0).div (hlin j) (hzero j)
  have hP : AnalyticAt ℂ P 0 := by
    dsimp only [P]
    exact (Finset.analyticAt_fun_sum Finset.univ fun j _ => hfrac j (a j * b j)).neg
  have hQ : AnalyticAt ℂ Q 0 := by
    dsimp only [Q]
    refine (Finset.analyticAt_fun_sum Finset.univ ?_).add
      (Finset.analyticAt_fun_sum Finset.univ fun j _ => hfrac j (a j ^ 3 * d j))
    intro j _
    have hnum : AnalyticAt ℂ (fun u : ℂ => a j ^ 2 * c j * (3 - 2 * a j * u)) 0 := by
      fun_prop
    exact hnum.div ((hlin j).pow 2) (pow_ne_zero 2 (hzero j))
  have he : ∀ᶠ u : ℂ in 𝓝[≠] 0, u ≠ 0 ∧ ∀ j, 1 - a j * u ≠ 0 := by
    have hj (j : ι) : ∀ᶠ u : ℂ in 𝓝 0, 1 - a j * u ≠ 0 :=
      (hlin j).continuousAt.tendsto.eventually_ne (hzero j)
    filter_upwards [self_mem_nhdsWithin,
      (eventually_all.mpr hj).filter_mono nhdsWithin_le_nhds] with u hu hu'
    exact ⟨hu, hu'⟩
  refine ⟨P, Q, hP, hQ, ?_, ?_⟩
  · filter_upwards [he] with u hu
    have hterm (j : ι) : b j / (u⁻¹ - a j) / u ^ 2 =
        b j / u + a j * b j / (1 - a j * u) := by
      have hd : 1 - u * a j ≠ 0 := by simpa only [mul_comm] using hu.2 j
      field_simp [hu.1, hu.2 j, hd]
      ring
    rw [Finset.sum_div]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.sum_div]
    dsimp only [P]
    ring
  · filter_upwards [he] with u hu
    have hfirst (j : ι) : c j / (u⁻¹ - a j) ^ 2 / u ^ 4 =
        c j / u ^ 2 + 2 * a j * c j / u +
          a j ^ 2 * c j * (3 - 2 * a j * u) / (1 - a j * u) ^ 2 := by
      have hd : 1 - u * a j ≠ 0 := by simpa only [mul_comm] using hu.2 j
      field_simp [hu.1, hu.2 j, hd]
      ring
    have hsecond (j : ι) : d j / (u⁻¹ - a j) / u ^ 4 =
        d j / u ^ 3 + a j * d j / u ^ 2 + a j ^ 2 * d j / u +
          a j ^ 3 * d j / (1 - a j * u) := by
      have hd : 1 - u * a j ≠ 0 := by simpa only [mul_comm] using hu.2 j
      field_simp [hu.1, hu.2 j, hd]
      ring
    rw [add_div, Finset.sum_div, Finset.sum_div]
    simp_rw [hfirst, hsecond]
    simp only [Q, Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum,
      add_div, mul_assoc]
    ring

/-- Kristensson, Theorem 3.2, pp. 34–35: the four moment constraints characterizing
ordinary infinity. The formula allows coincident marked points and zero residues. -/
theorem linearODEOrdinaryAtInfinity_partial_fractions_iff {n : ℕ}
    (a α β f : Fin n → ℂ) :
    LinearODEOrdinaryAtInfinity
      ![fun z => (∑ j, α j * β j / (z - a j) ^ 2) + ∑ j, f j / (z - a j),
        fun z => ∑ j, (1 - α j - β j) / (z - a j)] ↔
      (∑ j, (α j + β j)) = (n : ℂ) - 2 ∧ (∑ j, f j) = 0 ∧
      (∑ j, α j * β j) + (∑ j, a j * f j) = 0 ∧
      2 * (∑ j, a j * α j * β j) + (∑ j, a j ^ 2 * f j) = 0 := by
  let p := fun z => ∑ j, (1 - α j - β j) / (z - a j)
  let q := fun z => (∑ j, α j * β j / (z - a j) ^ 2) + ∑ j, f j / (z - a j)
  obtain ⟨P, Q, hP, hQ, heP, heQ⟩ := exists_analytic_reciprocal_principal_parts a
    (fun j => 1 - α j - β j) (fun j => α j * β j) f
  have hsum : 2 - (∑ j, (1 - α j - β j)) =
      (∑ j, (α j + β j)) - ((n : ℂ) - 2) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  constructor
  · intro h
    obtain ⟨g₀, hg₀, he₀⟩ := h 0
    obtain ⟨g₁, hg₁, he₁⟩ := h 1
    have he₀' : (fun u => linearODEReciprocalCoeff ![q, p] 0 u) =ᶠ[𝓝[≠] 0] g₀ := by
      simpa only [q, p] using he₀
    have he₁' : (fun u => linearODEReciprocalCoeff ![q, p] 1 u) =ᶠ[𝓝[≠] 0] g₁ := by
      simpa only [q, p] using he₁
    have hD : 2 - (∑ j, (1 - α j - β j)) = 0 := by
      apply ContinuousAt.eq_zero_of_eventuallyEq_const_div_sub_pow
        (hg₁.continuousAt.sub hP.continuousAt) (by norm_num : 0 < 1)
      filter_upwards [self_mem_nhdsWithin, he₁', heP] with u hu hgu hPu
      simp only [sub_zero, pow_one, Pi.sub_apply]
      rw [(linearODEReciprocalCoeff_two p q hu).2] at hgu
      dsimp only [p] at hgu
      rw [← hgu, hPu]
      ring
    have hC := ContinuousAt.coefficient_eq_zero_of_eventuallyEq_sum_div_pow
      (hg₀.continuousAt.sub hQ.continuousAt)
      ![2 * (∑ j, a j * (α j * β j)) + ∑ j, a j ^ 2 * f j,
        (∑ j, α j * β j) + ∑ j, a j * f j, ∑ j, f j]
      (by
        filter_upwards [self_mem_nhdsWithin, he₀', heQ] with u hu hgu hQu
        simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, sub_zero,
          pow_one, Nat.reduceAdd, Pi.sub_apply]
        rw [(linearODEReciprocalCoeff_two p q hu).1] at hgu
        dsimp only [q] at hgu
        rw [← hgu, hQu]
        dsimp
        ring)
    refine ⟨sub_eq_zero.mp (hsum ▸ hD), ?_, ?_, ?_⟩
    · simpa using hC 2
    · simpa using hC 1
    · simpa only [Matrix.cons_val_zero, mul_assoc] using hC 0
  · rintro ⟨hs, hf, hq₀, hq₁⟩
    have hD : 2 - (∑ j, (1 - α j - β j)) = 0 := by rw [hsum, hs, sub_self]
    have hq₁' : 2 * (∑ j, a j * (α j * β j)) + ∑ j, a j ^ 2 * f j = 0 := by
      simpa only [mul_assoc] using hq₁
    intro j
    have hj : j = 0 ∨ j = 1 := by
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hj with rfl | rfl
    · refine ⟨Q, hQ, ?_⟩
      filter_upwards [self_mem_nhdsWithin, heQ] with u hu hQu
      have hcoef := (linearODEReciprocalCoeff_two p q hu).1
      simpa only [hcoef, q, p, hf, hq₀, hq₁', zero_div, add_zero] using hQu
    · refine ⟨P, hP, ?_⟩
      filter_upwards [self_mem_nhdsWithin, heP] with u hu hPu
      have hcoef := (linearODEReciprocalCoeff_two p q hu).2
      simpa only [hcoef, q, p, hD, zero_div, add_zero] using hPu

/-- Kristensson, Theorem 3.1, p. 32: the weighted transformed coefficients at zero
extend analytically, with values giving the indicial polynomial at infinity. -/
theorem exists_analytic_reciprocal_partial_fractions {n : ℕ}
    (a α β f : Fin n → ℂ) (hf : ∑ j, f j = 0) :
    ∃ P Q : ℂ → ℂ, AnalyticAt ℂ P 0 ∧ AnalyticAt ℂ Q 0 ∧
      (fun t => 2 - (∑ j, (1 - α j - β j) / (t⁻¹ - a j)) / t)
        =ᶠ[𝓝[≠] 0] P ∧
      (fun t => ((∑ j, α j * β j / (t⁻¹ - a j) ^ 2) +
        ∑ j, f j / (t⁻¹ - a j)) / t ^ 2) =ᶠ[𝓝[≠] 0] Q ∧
      P 0 = 2 - ∑ j, (1 - α j - β j) ∧
      Q 0 = (∑ j, α j * β j) + ∑ j, a j * f j := by
  obtain ⟨P, Q, hP, hQ, heP, heQ, hP0, hQ0⟩ :=
    exists_analytic_reciprocal_partial_fractions_with_residue a
      (fun j => 1 - α j - β j) (fun j => α j * β j) f
  exact ⟨P, Q, hP, hQ, heP, by simpa only [hf, zero_div, add_zero] using heQ, hP0, hQ0⟩

/-- Kristensson, Theorem 3.1 and Comment 3.1, pp. 32, 36: the Fuchs relation for
the finite exponent pairs and the exponent pair at infinity. -/
theorem fuchs_relation_of_infinity_indicial {n : ℕ} (α β : Fin n → ℂ)
    {r s : ℂ} (hsum : r + s = (∑ j, (1 - α j - β j)) - 1) :
    r + s + (∑ j, (α j + β j)) = (n : ℂ) - 1 := by
  rw [hsum]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-- At most regular infinity forces both original second-order coefficients to
vanish at infinity; the zeroth-order coefficient still vanishes after multiplication by `z`. -/
theorem LinearODEAtMostRegularAtInfinity.tendsto_coefficients_zero {p q : ℂ → ℂ}
    (hinfty : LinearODEAtMostRegularAtInfinity ![q, p]) :
    Tendsto p (Bornology.cobounded ℂ) (𝓝 0) ∧
      Tendsto q (Bornology.cobounded ℂ) (𝓝 0) ∧
      Tendsto (fun z => z * q z) (Bornology.cobounded ℂ) (𝓝 0) := by
  obtain ⟨P, hP, heP⟩ := hinfty 1
  obtain ⟨Q, hQ, heQ⟩ := hinfty 0
  have heP' : (fun u : ℂ => u * linearODEReciprocalCoeff ![q, p] 1 u)
      =ᶠ[𝓝[≠] 0] P := by simpa using heP
  have heQ' : (fun u : ℂ => u ^ 2 * linearODEReciprocalCoeff ![q, p] 0 u)
      =ᶠ[𝓝[≠] 0] Q := by simpa using heQ
  have hp' : (fun u => p u⁻¹) =ᶠ[𝓝[≠] 0] (fun u => u * (2 - P u)) := by
    filter_upwards [self_mem_nhdsWithin, heP'] with u hu hPu
    have hu' : u ≠ 0 := hu
    rw [(linearODEReciprocalCoeff_two p q hu').2] at hPu
    calc
      p u⁻¹ = u * (2 - u * (2 / u - p u⁻¹ / u ^ 2)) := by
        field_simp [hu']
        ring
      _ = u * (2 - P u) := by rw [hPu]
  have hq' : (fun u => q u⁻¹) =ᶠ[𝓝[≠] 0] (fun u => u ^ 2 * Q u) := by
    filter_upwards [self_mem_nhdsWithin, heQ'] with u hu hQu
    have hu' : u ≠ 0 := hu
    rw [(linearODEReciprocalCoeff_two p q hu').1] at hQu
    calc
      q u⁻¹ = u ^ 2 * (u ^ 2 * (q u⁻¹ / u ^ 4)) := by field_simp [hu']
      _ = u ^ 2 * Q u := by rw [hQu]
  have htP : Tendsto (fun u : ℂ => p u⁻¹) (𝓝[≠] 0) (𝓝 0) := by
    have ht : ContinuousAt (fun u : ℂ => u * (2 - P u)) 0 :=
      continuousAt_id.mul (continuousAt_const.sub hP.continuousAt)
    simpa only [zero_mul] using
      (ht.tendsto.mono_left nhdsWithin_le_nhds).congr' hp'.symm
  have htQ : Tendsto (fun u : ℂ => q u⁻¹) (𝓝[≠] 0) (𝓝 0) := by
    have ht := (continuousAt_id.pow 2).mul hQ.continuousAt
    simpa only [Pi.mul_apply, Pi.pow_apply, id_eq,
      zero_pow (by decide : 2 ≠ 0), zero_mul] using
      (ht.tendsto.mono_left nhdsWithin_le_nhds).congr' hq'.symm
  have htZ : Tendsto (fun u : ℂ => u⁻¹ * q u⁻¹) (𝓝[≠] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun u : ℂ => u * Q u) 0 := continuousAt_id.mul hQ.continuousAt
    have he : (fun u : ℂ => u * Q u) =ᶠ[𝓝[≠] 0] (fun u => u⁻¹ * q u⁻¹) := by
      filter_upwards [self_mem_nhdsWithin, hq'] with u hu hQu
      rw [hQu]
      have hu' : u ≠ 0 := hu
      field_simp [hu']
    simpa only [zero_mul] using (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' he
  exact ⟨by simpa only [Function.comp_def, inv_inv] using
      htP.comp (tendsto_inv₀_cobounded' :
        Tendsto Inv.inv (Bornology.cobounded ℂ) (𝓝[≠] 0)),
    by simpa only [Function.comp_def, inv_inv] using
      htQ.comp (tendsto_inv₀_cobounded' :
        Tendsto Inv.inv (Bornology.cobounded ℂ) (𝓝[≠] 0)),
    by simpa only [Function.comp_def, inv_inv] using
      htZ.comp (tendsto_inv₀_cobounded' :
        Tendsto Inv.inv (Bornology.cobounded ℂ) (𝓝[≠] 0))⟩

end Complex
