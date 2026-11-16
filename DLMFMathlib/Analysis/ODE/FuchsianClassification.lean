/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.Singularities
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import TauCeti.Analysis.Contour.PolarPart.PartialFraction
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Classification of rational second-order Fuchsian equations

The partial fractions, moment constraints at infinity and exponent relation in
Kristensson, *Second Order Differential Equations*, Chapters 3–4. Ordinary marked
points are allowed: all regularity statements use `LinearODEAtMostRegularAt`.
The coefficient vector `![q, p]` represents `u″ + p u′ + q u = 0`.
Removable ratio germs give the finite weighted extensions, including coincident marked
points, and show preservation under logarithmic-derivative gauges.
Mathlib's inverse-function derivative rules compute the order-two reciprocal jets;
continuity of a weighted pole gives the obstruction to removable principal parts.
Finite Laurent-part uniqueness gives the four moment constraints, and Mathlib's
Liouville theorem rules out nonzero entire coefficients regular at infinity.
Open sets of punctured germ agreement supply entire representatives despite exceptional
point values, so the global nonordinary obstruction respects germ-based regularity.
TauCeti's `TauCeti.Contour.eqOn_sum_div_sub_of_tendsto` identifies the simple partial
fractions; Mathlib's analytic divided slope reduces double poles to that case.
Mathlib's meromorphic order characterizes bounded removable germs and converts the
reciprocal coefficient bounds into the ordinary-infinity criterion.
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

/-- A function analytic off finitely many distinct points, with analytic simple
weighted germs and zero limit at infinity, is the sum of its simple partial fractions.
This applies TauCeti's identification of simple poles by their limits. -/
theorem exists_partial_fractions_of_analytic_weighted_germs {n : ℕ}
    (a : Fin n → ℂ) (ha : Function.Injective a)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (Set.range a)ᶜ)
    (hlocal : ∀ j, ∃ P : ℂ → ℂ, AnalyticAt ℂ P (a j) ∧
      (fun z => (z - a j) * f z) =ᶠ[𝓝[≠] a j] P)
    (hlim : Tendsto f (Bornology.cobounded ℂ) (𝓝 0)) :
    ∃ b : Fin n → ℂ, ∀ z, z ∉ Set.range a → f z = ∑ j, b j / (z - a j) := by
  classical
  let S := Finset.univ.image a
  have hS : (↑S : Set ℂ) = Set.range a := by ext z; simp [S]
  choose P hP he using hlocal
  let c := fun z => limUnder (𝓝[≠] z) (fun w => (w - z) * f w)
  have hc (j : Fin n) : c (a j) = P j (a j) :=
    (((hP j).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (he j).symm).limUnder_eq
  have hident := TauCeti.Contour.eqOn_sum_div_sub_of_tendsto
    (S := S) (c := c) (by simpa only [hS] using hf.differentiableOn)
    (by
      intro z hz
      obtain ⟨j, rfl⟩ := (hS ▸ hz : z ∈ Set.range a)
      rw [hc]
      exact ((hP j).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (he j).symm)
    hlim
  refine ⟨fun j => c (a j), ?_⟩
  intro z hz
  rw [hident (by simpa only [hS, Set.mem_compl_iff] using hz)]
  exact Finset.sum_image (fun i _ j _ hij => ha hij)

/-- Removing the leading double-pole terms leaves analytic simple weighted germs
at every distinct marked point. The analytic divided slope removes the vanishing numerator. -/
theorem exists_analytic_weighted_sub_double_poles {n : ℕ}
    (a c : Fin n → ℂ) (ha : Function.Injective a)
    (q : ℂ → ℂ)
    (hlocal : ∀ i, ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q (a i) ∧
      (fun z => (z - a i) ^ 2 * q z) =ᶠ[𝓝[≠] a i] Q ∧ Q (a i) = c i) :
    ∀ i, ∃ R : ℂ → ℂ, AnalyticAt ℂ R (a i) ∧
      (fun z => (z - a i) * (q z - ∑ j, c j / (z - a j) ^ 2))
        =ᶠ[𝓝[≠] a i] R := by
  intro i
  obtain ⟨Q, hQ, heQ, hQ0⟩ := hlocal i
  obtain ⟨P, S, hP, hS, heP, heS, hP0, hS0⟩ :=
    exists_analytic_weighted_partial_fractions a (fun _ => 0) c (fun _ => 0) (a i)
  have hS0' : S (a i) = c i := by
    simpa only [ha.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hS0
  have heS' : (fun z => (z - a i) ^ 2 * ∑ j, c j / (z - a j) ^ 2)
      =ᶠ[𝓝[≠] a i] S := by simpa using heS
  refine ⟨dslope (Q - S) (a i), (hQ.sub hS).dslope (a i), ?_⟩
  filter_upwards [self_mem_nhdsWithin, heQ, heS'] with z hz hQz hSz
  rw [dslope_of_ne _ hz, slope_def_field]
  simp only [Pi.sub_apply, hQ0, hS0', sub_self, sub_zero]
  rw [← hQz, ← hSz]
  have hza : z - a i ≠ 0 := sub_ne_zero.mpr hz
  field_simp [hza]

/-- Kristensson, §3.1, pp. 29–32: coefficients ordinary away from finitely many
marked points and at most regular there and at infinity have these partial fractions. -/
theorem exists_partial_fractions_of_linearODEAtMostRegularAtInfinity {n : ℕ}
    (a : Fin n → ℂ) (ha : Function.Injective a) (p q : ℂ → ℂ)
    (hp : AnalyticOnNhd ℂ p (Set.range a)ᶜ)
    (hq : AnalyticOnNhd ℂ q (Set.range a)ᶜ)
    (hfinite : ∀ j, LinearODEAtMostRegularAt ![q, p] (a j))
    (hinfty : LinearODEAtMostRegularAtInfinity ![q, p]) :
    ∃ b c f : Fin n → ℂ, (∑ j, f j) = 0 ∧
      ∀ z, z ∉ Set.range a →
        p z = (∑ j, b j / (z - a j)) ∧
        q z = (∑ j, c j / (z - a j) ^ 2) + ∑ j, f j / (z - a j) := by
  classical
  obtain ⟨hplim, hqlim, _⟩ := hinfty.tendsto_coefficients_zero
  have hpfinite (j : Fin n) : ∃ P : ℂ → ℂ, AnalyticAt ℂ P (a j) ∧
      (fun z => (z - a j) * p z) =ᶠ[𝓝[≠] a j] P := by
    obtain ⟨P, hP, he⟩ := hfinite j 1
    exact ⟨P, hP, by simpa using he⟩
  obtain ⟨b, hb⟩ := exists_partial_fractions_of_analytic_weighted_germs
    a ha p hp hpfinite hplim
  have hqfinite (j : Fin n) : ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q (a j) ∧
      (fun z => (z - a j) ^ 2 * q z) =ᶠ[𝓝[≠] a j] Q := by
    obtain ⟨Q, hQ, he⟩ := hfinite j 0
    exact ⟨Q, hQ, by simpa using he⟩
  choose Q hQ heQ using hqfinite
  let c := fun j => Q j (a j)
  let D := fun z => ∑ j, c j / (z - a j) ^ 2
  let r := q - D
  have hD : AnalyticOnNhd ℂ D (Set.range a)ᶜ := by
    intro z hz
    apply Finset.analyticAt_fun_sum
    intro j _
    have hne : z - a j ≠ 0 := sub_ne_zero.mpr (fun he => hz ⟨j, he.symm⟩)
    have hden : AnalyticAt ℂ (fun w : ℂ => w - a j) z :=
      analyticAt_id.sub analyticAt_const
    exact (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => c j) z).div
      (hden.pow 2) (pow_ne_zero 2 hne)
  have hDlim : Tendsto D (Bornology.cobounded ℂ) (𝓝 0) := by
    have ht (j : Fin n) : Tendsto (fun z => c j / (z - a j) ^ 2)
        (Bornology.cobounded ℂ) (𝓝 0) := by
      have hi : Tendsto (fun z : ℂ => (z - a j)⁻¹)
          (Bornology.cobounded ℂ) (𝓝 0) :=
        tendsto_inv₀_cobounded.comp (tendsto_sub_const_cobounded (a j))
      simpa only [div_eq_mul_inv, inv_pow, zero_pow (by decide : 2 ≠ 0), mul_zero] using
        (tendsto_const_nhds (x := c j)).mul (hi.pow 2)
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => ht j)
  have hrfinite : ∀ i, ∃ R : ℂ → ℂ, AnalyticAt ℂ R (a i) ∧
      (fun z => (z - a i) * r z) =ᶠ[𝓝[≠] a i] R :=
    exists_analytic_weighted_sub_double_poles a c ha q (fun i => ⟨Q i, hQ i, heQ i, rfl⟩)
  obtain ⟨f, hf⟩ := exists_partial_fractions_of_analytic_weighted_germs
    a ha r (hq.sub hD) hrfinite
    (by simpa only [r, Pi.sub_def, sub_zero] using hqlim.sub hDlim)
  have hqformula (z : ℂ) (hz : z ∉ Set.range a) :
      q z = (∑ j, c j / (z - a j) ^ 2) + ∑ j, f j / (z - a j) := by
    have h := hf z hz
    dsimp only [r, Pi.sub_apply, D] at h
    rw [← h]
    ring
  have hfsum : (∑ j, f j) = 0 := by
    obtain ⟨g, hg, he⟩ := hinfty 0
    obtain ⟨P, R, hP, hR, heP, heR, _⟩ :=
      exists_analytic_reciprocal_partial_fractions_with_residue a (fun _ => 0) c f
    have haway : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u⁻¹ ∉ Set.range a :=
      tendsto_inv₀_nhdsNE_zero.eventually
        (Bornology.isBounded_def.mp (Set.finite_range a).isBounded)
    apply ContinuousAt.eq_zero_of_eventuallyEq_const_div_sub_pow
      (hg.continuousAt.sub hR.continuousAt) (by norm_num : 0 < 1)
    filter_upwards [self_mem_nhdsWithin, he, heR, haway] with u hu hgu hRu hau
    have hu' : u ≠ 0 := hu
    have hgu' : u ^ 2 * linearODEReciprocalCoeff ![q, p] 0 u = g u := by
      simpa using hgu
    rw [(linearODEReciprocalCoeff_two p q hu').1, hqformula _ hau] at hgu'
    have hcancel (v : ℂ) : u ^ 2 * (v / u ^ 4) = v / u ^ 2 := by field_simp [hu']
    rw [hcancel, hRu] at hgu'
    simp only [sub_zero, pow_one, Pi.sub_apply]
    rw [← hgu']
    ring
  exact ⟨b, c, f, hfsum, fun z hz => ⟨hb z hz, hqformula z hz⟩⟩

/-- Locally analytic punctured germs have an entire representative. At every continuity
point of the original function, the representative has the same value. -/
theorem exists_entire_of_locally_analytic_punctured_germs (f : ℂ → ℂ)
    (h : ∀ z, ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ f =ᶠ[𝓝[≠] z] g) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ z, f =ᶠ[𝓝[≠] z] F) ∧
      ∀ z, ContinuousAt f z → F z = f z := by
  let F := fun z => limUnder (𝓝[≠] z) f
  have hlocal (z : ℂ) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ F =ᶠ[𝓝 z] g ∧
      f =ᶠ[𝓝[≠] z] g := by
    obtain ⟨g, hg, he⟩ := h z
    refine ⟨g, hg, ?_, he⟩
    have hopen : IsOpen {w : ℂ | f =ᶠ[𝓝[≠] w] g} :=
      isOpen_setOfPred_eventually_nhdsWithin
    filter_upwards [hopen.mem_nhds he, hg.eventually_analyticAt] with w hew hgw
    exact ((hgw.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      hew.symm).limUnder_eq
  refine ⟨F, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨g, hg, he, _⟩ := hlocal z
    exact (hg.congr he.symm).differentiableAt
  · intro z
    obtain ⟨g, _, hF, hf⟩ := hlocal z
    exact hf.trans (hF.filter_mono nhdsWithin_le_nhds).symm
  · intro z hz
    exact (hz.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq

/-- A function agreeing with an analytic punctured germ is continuous at every
sufficiently close point other than the center. -/
theorem _root_.AnalyticAt.eventually_continuousAt_of_eventuallyEq_nhdsNE
    {f g : ℂ → ℂ} {a : ℂ} (hg : AnalyticAt ℂ g a) (he : f =ᶠ[𝓝[≠] a] g) :
    ∀ᶠ u in 𝓝[≠] a, ContinuousAt f u := by
  have he' : ∀ᶠ u in 𝓝[≠] a, f =ᶠ[𝓝[{a}ᶜ] u] g :=
    (eventually_nhds_nhdsWithin.mpr he).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, he',
    hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with u hu heu hgu
  have hu' : u ≠ a := hu
  rw [hu'.nhdsWithin_compl_singleton] at heu
  exact hgu.continuousAt.congr heu.symm

/-- Kristensson, §4.1, pp. 43–44: an equation ordinary at all finite points and
at most regular at infinity has both coefficient germs identically zero. Pointwise
analyticity excludes arbitrary exceptional totalizations. -/
theorem eq_zero_of_entire_linearODEAtMostRegularAtInfinity {p q : ℂ → ℂ}
    (hp : Differentiable ℂ p) (hq : Differentiable ℂ q)
    (hinfty : LinearODEAtMostRegularAtInfinity ![q, p]) : p = 0 ∧ q = 0 := by
  obtain ⟨hpzero, hqzero, _⟩ := hinfty.tendsto_coefficients_zero
  have hpzero' : Tendsto p (cocompact ℂ) (𝓝 0) := by
    simpa only [Metric.cobounded_eq_cocompact] using hpzero
  have hqzero' : Tendsto q (cocompact ℂ) (𝓝 0) := by
    simpa only [Metric.cobounded_eq_cocompact] using hqzero
  exact ⟨hp.eq_const_of_tendsto_cocompact hpzero',
    hq.eq_const_of_tendsto_cocompact hqzero'⟩

/-- Kristensson, §4.1, p. 43: a normalized scalar second-order equation cannot
have ordinary coefficients everywhere on the Riemann sphere. -/
theorem not_linearODEOrdinaryAt_everywhere_and_infinity (p q : ℂ → ℂ) :
    ¬((∀ z, LinearODEOrdinaryAt ![q, p] z) ∧ LinearODEOrdinaryAtInfinity ![q, p]) := by
  rintro ⟨hfinite, hinfty⟩
  obtain ⟨p', hp', hep', hpvalue⟩ := exists_entire_of_locally_analytic_punctured_germs p (by
    intro z
    obtain ⟨g, hg, he⟩ := hfinite z 1
    exact ⟨g, hg, by simpa using he⟩)
  obtain ⟨q', hq', heq', hqvalue⟩ := exists_entire_of_locally_analytic_punctured_germs q (by
    intro z
    obtain ⟨g, hg, he⟩ := hfinite z 0
    exact ⟨g, hg, by simpa using he⟩)
  obtain ⟨P, hP, heP⟩ := hinfty 1
  obtain ⟨Q, hQ, heQ⟩ := hinfty 0
  have heP' : (fun u => p u⁻¹) =ᶠ[𝓝[≠] 0]
      (fun u => u * (2 - u * P u)) := by
    filter_upwards [self_mem_nhdsWithin, heP] with u hu hPu
    have hu' : u ≠ 0 := hu
    rw [(linearODEReciprocalCoeff_two p q hu').2] at hPu
    calc
      p u⁻¹ = u * (2 - u * (2 / u - p u⁻¹ / u ^ 2)) := by
        field_simp [hu']
        ring
      _ = u * (2 - u * P u) := by rw [hPu]
  have heQ' : (fun u => q u⁻¹) =ᶠ[𝓝[≠] 0] (fun u => u ^ 4 * Q u) := by
    filter_upwards [self_mem_nhdsWithin, heQ] with u hu hQu
    have hu' : u ≠ 0 := hu
    rw [(linearODEReciprocalCoeff_two p q hu').1] at hQu
    rw [← hQu]
    field_simp [hu']
  have hpI : AnalyticAt ℂ (fun u : ℂ => u * (2 - u * P u)) 0 :=
    analyticAt_id.mul (analyticAt_const.sub (analyticAt_id.mul hP))
  have hqI : AnalyticAt ℂ (fun u : ℂ => u ^ 4 * Q u) 0 :=
    (analyticAt_id.pow 4).mul hQ
  have heqp : (fun u => p' u⁻¹) =ᶠ[𝓝[≠] 0] (fun u => p u⁻¹) := by
    filter_upwards [self_mem_nhdsWithin,
      AnalyticAt.eventually_continuousAt_of_eventuallyEq_nhdsNE hpI heP'] with u hu hcu
    have hcI : ContinuousAt (fun u => p u⁻¹) (u⁻¹)⁻¹ := by
      simpa only [inv_inv] using hcu
    have hc : ContinuousAt p u⁻¹ := by
      simpa only [Function.comp_def, inv_inv] using
        hcI.comp (continuousAt_inv₀ (inv_ne_zero (hu : u ≠ 0)))
    exact hpvalue _ hc
  have heqq : (fun u => q' u⁻¹) =ᶠ[𝓝[≠] 0] (fun u => q u⁻¹) := by
    filter_upwards [self_mem_nhdsWithin,
      AnalyticAt.eventually_continuousAt_of_eventuallyEq_nhdsNE hqI heQ'] with u hu hcu
    have hcI : ContinuousAt (fun u => q u⁻¹) (u⁻¹)⁻¹ := by
      simpa only [inv_inv] using hcu
    have hc : ContinuousAt q u⁻¹ := by
      simpa only [Function.comp_def, inv_inv] using
        hcI.comp (continuousAt_inv₀ (inv_ne_zero (hu : u ≠ 0)))
    exact hqvalue _ hc
  have hinfty' : LinearODEOrdinaryAtInfinity ![q', p'] := by
    intro j
    obtain ⟨g, hg, he⟩ := hinfty j
    refine ⟨g, hg, ?_⟩
    filter_upwards [self_mem_nhdsWithin, he, heqp, heqq] with u hu hgu hpu hqu
    have hu' : u ≠ 0 := hu
    have hj : j = 0 ∨ j = 1 := by
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hj with rfl | rfl
    · rw [(linearODEReciprocalCoeff_two p' q' hu').1, hqu,
        ← (linearODEReciprocalCoeff_two p q hu').1]
      exact hgu
    · rw [(linearODEReciprocalCoeff_two p' q' hu').2, hpu,
        ← (linearODEReciprocalCoeff_two p q hu').2]
      exact hgu
  obtain ⟨hpzero, hqzero⟩ := eq_zero_of_entire_linearODEAtMostRegularAtInfinity
    hp' hq' hinfty'.atMostRegular
  obtain ⟨g, hg, he⟩ := hinfty' 1
  have htwo : (2 : ℂ) = 0 := by
    apply ContinuousAt.eq_zero_of_eventuallyEq_const_div_sub_pow hg.continuousAt
      (by norm_num : 0 < 1)
    filter_upwards [self_mem_nhdsWithin, he] with u hu hgu
    rw [(linearODEReciprocalCoeff_two p' q' (hu : u ≠ 0)).2] at hgu
    simpa only [sub_zero, pow_one, hpzero, Pi.zero_apply, zero_div, sub_zero] using hgu
  norm_num at htwo

/-- Kristensson, Theorem 3.3, pp. 36–37, with removable points allowed: shifting
the exponent pairs by a logarithmic-derivative gauge preserves at most regular behavior. -/
theorem linearODEAtMostRegularAt_gauge_partial_fractions {n : ℕ}
    (a ρ : Fin n → ℂ) (p q : ℂ → ℂ) (z₀ : ℂ)
    (hregular : LinearODEAtMostRegularAt ![q, p] z₀) :
    LinearODEAtMostRegularAt
      ![fun z => q z + p z * (∑ j, ρ j / (z - a j)) -
          (∑ j, ρ j / (z - a j) ^ 2) + (∑ j, ρ j / (z - a j)) ^ 2,
        fun z => p z + 2 * ∑ j, ρ j / (z - a j)] z₀ := by
  obtain ⟨P, hP, heP⟩ := hregular 1
  obtain ⟨Q, hQ, heQ⟩ := hregular 0
  have heP' : (fun z => (z - z₀) * p z) =ᶠ[𝓝[≠] z₀] P := by simpa using heP
  have heQ' : (fun z => (z - z₀) ^ 2 * q z) =ᶠ[𝓝[≠] z₀] Q := by simpa using heQ
  obtain ⟨R, S, hR, hS, heR, heS, _⟩ :=
    exists_analytic_weighted_partial_fractions a ρ ρ (fun _ => 0) z₀
  have heS' : (fun z => (z - z₀) ^ 2 * ∑ j, ρ j / (z - a j) ^ 2)
      =ᶠ[𝓝[≠] z₀] S := by simpa using heS
  intro k
  have hk : k = 0 ∨ k = 1 := by
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hk with rfl | rfl
  · refine ⟨fun z => Q z + P z * R z - S z + R z ^ 2,
      ((hQ.add (hP.mul hR)).sub hS).add (hR.pow 2), ?_⟩
    have he : (fun z => (z - z₀) ^ 2 * (q z + p z * (∑ j, ρ j / (z - a j)) -
        (∑ j, ρ j / (z - a j) ^ 2) + (∑ j, ρ j / (z - a j)) ^ 2))
        =ᶠ[𝓝[≠] z₀] (fun z => Q z + P z * R z - S z + R z ^ 2) := by
      filter_upwards [heP', heQ', heR, heS'] with z hp hq hr hs
      rw [← hp, ← hq, ← hr, ← hs]
      ring
    simpa using he
  · refine ⟨fun z => P z + 2 * R z, hP.add (analyticAt_const.mul hR), ?_⟩
    have he : (fun z => (z - z₀) * (p z + 2 * ∑ j, ρ j / (z - a j)))
        =ᶠ[𝓝[≠] z₀] (fun z => P z + 2 * R z) := by
      filter_upwards [heP', heR] with z hp hr
      rw [← hp, ← hr]
      ring
    simpa using he

/-- The finite weighted coefficients have the prescribed indicial values at each
marked point, with the singular values interpreted by analytic germs. Kristensson,
Chapter 3, Theorem 3.1, p. 32. -/
theorem exists_analytic_weighted_partial_fractions_at {n : ℕ}
    (a α β f : Fin n → ℂ) (ha : Function.Injective a) (i : Fin n) :
    ∃ P Q : ℂ → ℂ, AnalyticAt ℂ P (a i) ∧ AnalyticAt ℂ Q (a i) ∧
      (fun z => (z - a i) * ∑ j, (1 - α j - β j) / (z - a j))
        =ᶠ[𝓝[≠] a i] P ∧
      (fun z => (z - a i) ^ 2 *
        ((∑ j, α j * β j / (z - a j) ^ 2) + ∑ j, f j / (z - a j)))
        =ᶠ[𝓝[≠] a i] Q ∧
      P (a i) = 1 - α i - β i ∧ Q (a i) = α i * β i := by
  simpa only [ha.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using
    exists_analytic_weighted_partial_fractions a (fun j => 1 - α j - β j)
      (fun j => α j * β j) f (a i)

/-- A meromorphic germ extends analytically exactly when it is bounded. The normed
space of values need not be complete, because the meromorphic normal form supplies the extension. -/
theorem _root_.MeromorphicAt.exists_analyticAt_iff_isBigO_one
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : 𝕜 → E} {a : 𝕜} (hf : MeromorphicAt f a) :
    (∃ g : 𝕜 → E, AnalyticAt 𝕜 g a ∧ f =ᶠ[𝓝[≠] a] g) ↔
      f =O[𝓝[≠] a] (fun _ => (1 : ℝ)) := by
  constructor
  · rintro ⟨g, hg, he⟩
    have hb : IsBoundedUnder (· ≤ ·) (𝓝[≠] a) (fun z => ‖g z‖) :=
      (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).norm.isBoundedUnder_le
    have hb' : g =O[𝓝[≠] a] (fun _ => (1 : ℝ)) := Filter.IsBoundedUnder.isBigO_one ℝ hb
    exact hb'.congr' he.symm EventuallyEq.rfl
  · intro hb
    apply hf.meromorphicOrderAt_nonneg_iff.mp
    by_contra hn
    have ht := tendsto_norm_cobounded_atTop.comp
      (tendsto_cobounded_of_meromorphicOrderAt_neg (lt_of_not_ge hn))
    exact not_isBoundedUnder_of_tendsto_atTop ht ((isBigO_one_iff (F := ℝ)).mp hb)
/-- A negative integer-power bound at infinity is equivalent, after inversion and
division by the matching natural power, to boundedness on a punctured neighborhood of zero. -/
theorem _root_.Asymptotics.isBigO_cobounded_zpow_neg_iff
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (f : 𝕜 → 𝕜) (m : ℕ) :
    f =O[Bornology.cobounded 𝕜] (fun z => z ^ (-(m : ℤ))) ↔
      (fun u => f u⁻¹ / u ^ m) =O[𝓝[≠] 0] (fun _ => (1 : ℝ)) := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := isBigO_iff.mp h
    apply isBigO_iff.mpr
    refine ⟨C, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      tendsto_inv₀_nhdsNE_zero.eventually hC] with u hu hfu
    have hpos : 0 < ‖u ^ m‖ := norm_pos_iff.mpr (pow_ne_zero m (hu : u ≠ 0))
    simp only [norm_one, mul_one, norm_div]
    apply (div_le_iff₀ hpos).mpr
    simpa only [inv_zpow, zpow_neg, zpow_natCast, inv_pow, inv_inv] using hfu
  · intro h
    obtain ⟨C, hC⟩ := isBigO_iff.mp h
    apply isBigO_iff.mpr
    refine ⟨C, ?_⟩
    have haway : ∀ᶠ z : 𝕜 in Bornology.cobounded 𝕜, z ≠ 0 :=
      Bornology.isBounded_def.mp (Set.finite_singleton (0 : 𝕜)).isBounded
    filter_upwards [haway, tendsto_inv₀_cobounded'.eventually hC] with z hz hzf
    have hpos : 0 < ‖(z⁻¹) ^ m‖ := norm_pos_iff.mpr (pow_ne_zero m (inv_ne_zero hz))
    simp only [inv_inv, norm_one, mul_one, norm_div] at hzf
    have hbound := (div_le_iff₀ hpos).mp hzf
    simpa only [zpow_neg, zpow_natCast, inv_pow] using hbound

/-- For a second-order equation whose original coefficients are meromorphic in the
reciprocal coordinate, ordinary infinity is equivalent to the two coefficient decay bounds. -/
theorem linearODEOrdinaryAtInfinity_two_iff_isBigO (p q : ℂ → ℂ)
    (hp : MeromorphicAt (fun u => p u⁻¹) 0) (hq : MeromorphicAt (fun u => q u⁻¹) 0) :
    LinearODEOrdinaryAtInfinity ![q, p] ↔
      (fun z => p z - 2 / z) =O[Bornology.cobounded ℂ] (fun z => z ^ (-2 : ℤ)) ∧
      q =O[Bornology.cobounded ℂ] (fun z => z ^ (-4 : ℤ)) := by
  let R₀ := fun u : ℂ => q u⁻¹ / u ^ 4
  let R₁ := fun u : ℂ => (p u⁻¹ - 2 * u) / u ^ 2
  have hm₀ : MeromorphicAt R₀ 0 := hq.div (analyticAt_id.meromorphicAt.pow 4)
  have hm₁ : MeromorphicAt R₁ 0 :=
    (hp.sub (analyticAt_const.mul analyticAt_id).meromorphicAt).div
      (analyticAt_id.meromorphicAt.pow 2)
  have h₀ := MeromorphicAt.exists_analyticAt_iff_isBigO_one hm₀
  have h₁ := MeromorphicAt.exists_analyticAt_iff_isBigO_one hm₁
  have hscale₀ : q =O[Bornology.cobounded ℂ] (fun z => z ^ (-4 : ℤ)) ↔
      R₀ =O[𝓝[≠] 0] (fun _ => (1 : ℝ)) := by
    simpa only [R₀, Nat.cast_ofNat] using Asymptotics.isBigO_cobounded_zpow_neg_iff q 4
  have hscale₁ : (fun z => p z - 2 / z) =O[Bornology.cobounded ℂ]
      (fun z => z ^ (-2 : ℤ)) ↔ R₁ =O[𝓝[≠] 0] (fun _ => (1 : ℝ)) := by
    simpa only [R₁, div_inv_eq_mul, Nat.cast_ofNat] using
      Asymptotics.isBigO_cobounded_zpow_neg_iff (fun z => p z - 2 / z) 2
  have hordinary : LinearODEOrdinaryAtInfinity ![q, p] ↔
      (∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ R₀ =ᶠ[𝓝[≠] 0] g) ∧
      (∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ R₁ =ᶠ[𝓝[≠] 0] g) := by
    constructor
    · intro h
      obtain ⟨Q, hQ, heQ⟩ := h 0
      obtain ⟨P, hP, heP⟩ := h 1
      refine ⟨⟨Q, hQ, ?_⟩, ⟨-P, hP.neg, ?_⟩⟩
      · filter_upwards [self_mem_nhdsWithin, heQ] with u hu hQu
        exact ((linearODEReciprocalCoeff_two p q (hu : u ≠ 0)).1.symm).trans hQu
      · filter_upwards [self_mem_nhdsWithin, heP] with u hu hPu
        have hu' : u ≠ 0 := hu
        rw [(linearODEReciprocalCoeff_two p q hu').2] at hPu
        dsimp only [R₁, Pi.neg_apply]
        rw [← hPu]
        field_simp [hu']
        ring
    · rintro ⟨⟨Q, hQ, heQ⟩, ⟨P, hP, heP⟩⟩ j
      have hj : j = 0 ∨ j = 1 := by
        fin_cases j
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hj with rfl | rfl
      · refine ⟨Q, hQ, ?_⟩
        filter_upwards [self_mem_nhdsWithin, heQ] with u hu hQu
        exact (linearODEReciprocalCoeff_two p q (hu : u ≠ 0)).1.trans hQu
      · refine ⟨-P, hP.neg, ?_⟩
        filter_upwards [self_mem_nhdsWithin, heP] with u hu hPu
        have hu' : u ≠ 0 := hu
        rw [(linearODEReciprocalCoeff_two p q hu').2]
        dsimp only [R₁] at hPu
        dsimp only [Pi.neg_apply]
        rw [← hPu]
        field_simp [hu']
        ring
  rw [hordinary, h₀, h₁]
  exact ⟨fun h => ⟨hscale₁.mpr h.2, hscale₀.mpr h.1⟩,
    fun h => ⟨hscale₀.mp h.2, hscale₁.mp h.1⟩⟩

/-- For rational Fuchsian coefficients, ordinary infinity is equivalently the two
explicit asymptotic order conditions. Kristensson, Chapter 3, Theorem 3.2,
pp. 34–35. Analyticity of the rational germs is essential for the converse. -/
theorem linearODEOrdinaryAtInfinity_partial_fractions_iff_isBigO {n : ℕ}
    (a α β f : Fin n → ℂ) :
    let p := fun z => ∑ j, (1 - α j - β j) / (z - a j)
    let q := fun z => (∑ j, α j * β j / (z - a j) ^ 2) + ∑ j, f j / (z - a j)
    LinearODEOrdinaryAtInfinity ![q, p] ↔
      Asymptotics.IsBigO (comap (fun z : ℂ => ‖z‖) atTop)
        (fun z : ℂ => p z - 2 / z) (fun z : ℂ => z ^ (-2 : ℤ)) ∧
      Asymptotics.IsBigO (comap (fun z : ℂ => ‖z‖) atTop)
        q (fun z : ℂ => z ^ (-4 : ℤ)) := by
  let p := fun z => ∑ j, (1 - α j - β j) / (z - a j)
  let q := fun z => (∑ j, α j * β j / (z - a j) ^ 2) + ∑ j, f j / (z - a j)
  have hden (j : Fin n) : MeromorphicAt (fun u : ℂ => u⁻¹ - a j) 0 := by
    exact (analyticAt_id.meromorphicAt.inv).sub (MeromorphicAt.const (a j) 0)
  have hdiv (j : Fin n) (v : ℂ) (m : ℕ) :
      MeromorphicAt (fun u : ℂ => v / (u⁻¹ - a j) ^ m) 0 :=
    (MeromorphicAt.const v 0).div ((hden j).pow m)
  have hp : MeromorphicAt (fun u => p u⁻¹) 0 := by
    dsimp only [p]
    apply MeromorphicAt.fun_sum
    intro j _
    simpa only [pow_one] using hdiv j (1 - α j - β j) 1
  have hq : MeromorphicAt (fun u => q u⁻¹) 0 := by
    dsimp only [q]
    exact (MeromorphicAt.fun_sum fun j _ => hdiv j (α j * β j) 2).add
      (MeromorphicAt.fun_sum fun j _ => by simpa only [pow_one] using hdiv j (f j) 1)
  simpa only [comap_norm_atTop] using linearODEOrdinaryAtInfinity_two_iff_isBigO p q hp hq

/-- A power gauge shifts every finite indicial root by minus its local exponent.
At infinity the same identity uses minus the total gauge exponent, giving the
opposite root shift. Kristensson, Chapter 3, Theorem 3.3, pp. 36–37. -/
theorem indicial_gauge_shift (p q ρ r : ℂ) :
    r * (r - 1) + (p + 2 * ρ) * r + q + ρ * p + ρ * (ρ - 1) =
      (r + ρ) * (r + ρ - 1) + p * (r + ρ) + q := by
  ring

/-- Three partial-fraction pole pairs satisfy Papperitz's cyclic formula when the
zeroth, first and second infinity moments vanish. Only the evaluation point avoids the poles. -/
theorem sum_partial_fractions_three_eq_papperitz (a b c A B C f g h z : ℂ)
    (hza : z - a ≠ 0) (hzb : z - b ≠ 0) (hzc : z - c ≠ 0)
    (h0 : f + g + h = 0) (h1 : A + B + C + a * f + b * g + c * h = 0)
    (h2 : 2 * (a * A + b * B + c * C) + a ^ 2 * f + b ^ 2 * g + c ^ 2 * h = 0) :
    A / (z - a) ^ 2 + B / (z - b) ^ 2 + C / (z - c) ^ 2 +
      f / (z - a) + g / (z - b) + h / (z - c) =
      (A * (a - b) * (a - c) / (z - a) +
        B * (b - c) * (b - a) / (z - b) +
        C * (c - a) * (c - b) / (z - c)) / ((z - a) * (z - b) * (z - c)) := by
  field_simp [hza, hzb, hzc]
  linear_combination
    ((z - a) * (z - b) * (z - c) *
      (z ^ 2 - (a + b + c) * z + (a * b + a * c + b * c))) * h0 +
    ((z - a) * (z - b) * (z - c) * (z - (a + b + c))) * h1 +
    ((z - a) * (z - b) * (z - c)) * h2

/-- Three finite regular singularities with ordinary infinity are uniquely determined
by their exponent pairs: the coefficient is Papperitz's cyclic rational formula.
Kristensson, Chapter 4, (4.4), pp. 50–51; Olver, Chapter 5, Theorem 8.1,
pp. 156–158. Pointwise analyticity off the marked points excludes arbitrary
exceptional totalizations there. -/
theorem eq_papperitz_coefficients_of_regularSingular
    (a α β : Fin 3 → ℂ) (ha : Function.Injective a) {p q : ℂ → ℂ}
    (hp : AnalyticOnNhd ℂ p (Set.range a)ᶜ)
    (hq : AnalyticOnNhd ℂ q (Set.range a)ᶜ)
    (hlocal : ∀ i : Fin 3, ∃ P Q : ℂ → ℂ,
      AnalyticAt ℂ P (a i) ∧ AnalyticAt ℂ Q (a i) ∧
      (fun z => (z - a i) * p z) =ᶠ[𝓝[≠] a i] P ∧
      (fun z => (z - a i) ^ 2 * q z) =ᶠ[𝓝[≠] a i] Q ∧
      P (a i) = 1 - α i - β i ∧ Q (a i) = α i * β i)
    (hinfty : LinearODEOrdinaryAtInfinity ![q, p]) :
    (∑ i, (α i + β i)) = 1 ∧
      ∀ z, z ∉ Set.range a →
        p z = (∑ i, (1 - α i - β i) / (z - a i)) ∧
        q z = (∑ i : Fin 3,
          α i * β i * (a i - a (i + 1)) * (a i - a (i + 2)) / (z - a i)) /
            ∏ i, (z - a i) := by
  have hfinite (i : Fin 3) : LinearODEAtMostRegularAt ![q, p] (a i) := by
    obtain ⟨P, Q, hP, hQ, heP, heQ, _⟩ := hlocal i
    intro j
    have hj : j = 0 ∨ j = 1 := by
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hj with rfl | rfl
    · exact ⟨Q, hQ, by simpa using heQ⟩
    · exact ⟨P, hP, by simpa using heP⟩
  obtain ⟨b, c, f, hf, hformula⟩ :=
    exists_partial_fractions_of_linearODEAtMostRegularAtInfinity a ha p q hp hq hfinite
    hinfty.atMostRegular
  have hcoeff (i : Fin 3) : b i = 1 - α i - β i ∧ c i = α i * β i := by
    obtain ⟨P, Q, hP, hQ, heP, heQ, hP0, hQ0⟩ := hlocal i
    obtain ⟨R, S, hR, hS, heR, heS, hR0, hS0⟩ :=
      exists_analytic_weighted_partial_fractions a b c f (a i)
    have hR0' : R (a i) = b i := by
      simpa only [ha.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hR0
    have hS0' : S (a i) = c i := by
      simpa only [ha.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hS0
    have haway : ∀ᶠ z in 𝓝[≠] (a i), z ∉ Set.range a :=
      mem_codiscrete_iff_forall_mem_nhdsNE.mp
        (compl_finite_mem_codiscreteWithin (Set.finite_range a)) (a i)
    have hPR : P =ᶠ[𝓝[≠] a i] R := by
      filter_upwards [heP, heR, haway] with z hPz hRz hz
      rw [← hPz, (hformula z hz).1, hRz]
    have hQS : Q =ᶠ[𝓝[≠] a i] S := by
      filter_upwards [heQ, heS, haway] with z hQz hSz hz
      rw [← hQz, (hformula z hz).2, hSz]
    have hPR0 : P (a i) = R (a i) := tendsto_nhds_unique
      (hP.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hPR.symm)
    have hQS0 : Q (a i) = S (a i) := tendsto_nhds_unique
      (hQ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hS.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hQS.symm)
    exact ⟨hR0'.symm.trans (hPR0.symm.trans hP0),
      hS0'.symm.trans (hQS0.symm.trans hQ0)⟩
  have hb : b = fun i => 1 - α i - β i := funext fun i => (hcoeff i).1
  have hc : c = fun i => α i * β i := funext fun i => (hcoeff i).2
  subst b
  subst c
  let p' := fun z => ∑ i, (1 - α i - β i) / (z - a i)
  let q' := fun z => (∑ i, α i * β i / (z - a i) ^ 2) + ∑ i, f i / (z - a i)
  have hinfty' : LinearODEOrdinaryAtInfinity ![q', p'] := by
    have haway : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u⁻¹ ∉ Set.range a :=
      tendsto_inv₀_nhdsNE_zero.eventually
        (Bornology.isBounded_def.mp (Set.finite_range a).isBounded)
    intro j
    obtain ⟨g, hg, he⟩ := hinfty j
    refine ⟨g, hg, ?_⟩
    filter_upwards [self_mem_nhdsWithin, he, haway] with u hu hgu hau
    have hu' : u ≠ 0 := hu
    have hp'u : p' u⁻¹ = p u⁻¹ := (hformula _ hau).1.symm
    have hq'u : q' u⁻¹ = q u⁻¹ := (hformula _ hau).2.symm
    have hj : j = 0 ∨ j = 1 := by
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hj with rfl | rfl
    · rw [(linearODEReciprocalCoeff_two p' q' hu').1, hq'u,
        ← (linearODEReciprocalCoeff_two p q hu').1]
      exact hgu
    · rw [(linearODEReciprocalCoeff_two p' q' hu').2, hp'u,
        ← (linearODEReciprocalCoeff_two p q hu').2]
      exact hgu
  obtain ⟨hs, _, h1, h2⟩ :=
    (linearODEOrdinaryAtInfinity_partial_fractions_iff a α β f).mp hinfty'
  refine ⟨by convert hs using 1; norm_num, ?_⟩
  intro z hz
  refine ⟨(hformula z hz).1, ?_⟩
  have hza (i : Fin 3) : z - a i ≠ 0 := sub_ne_zero.mpr (fun he => hz ⟨i, he.symm⟩)
  have h0' : f 0 + f 1 + f 2 = 0 := by simpa only [Fin.sum_univ_three] using hf
  have h1' : α 0 * β 0 + α 1 * β 1 + α 2 * β 2 +
      a 0 * f 0 + a 1 * f 1 + a 2 * f 2 = 0 := by
    simpa only [Fin.sum_univ_three, add_assoc] using h1
  have h2' : 2 * (a 0 * (α 0 * β 0) + a 1 * (α 1 * β 1) + a 2 * (α 2 * β 2)) +
      a 0 ^ 2 * f 0 + a 1 ^ 2 * f 1 + a 2 ^ 2 * f 2 = 0 := by
    simpa only [Fin.sum_univ_three, mul_assoc, add_assoc] using h2
  rw [(hformula z hz).2]
  have halgebra := sum_partial_fractions_three_eq_papperitz (a 0) (a 1) (a 2)
    (α 0 * β 0) (α 1 * β 1) (α 2 * β 2) (f 0) (f 1) (f 2) z
    (hza 0) (hza 1) (hza 2) h0' h1' h2'
  simpa [Fin.sum_univ_three, Fin.prod_univ_three, add_assoc] using halgebra

end Complex
