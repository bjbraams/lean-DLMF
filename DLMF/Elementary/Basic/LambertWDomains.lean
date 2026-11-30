/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Elementary.Basic.LogExp
public import DLMF.Elementary.Basic.LambertWConstruction
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Domains and branch families of the Lambert W function

The principal and branch domains of Lambert W, injectivity of `w e^w`, the normalized branch
family, and the definitions and defining equations of `W_k`, Wright's omega function and the
tree T-function (DLMF §4.13).

## Main definitions

* `LambertBranchFamily`: the analytic and boundary normalization determining every integer
  branch.
* `lambertPrincipalDomain`, `lambertBranchDomain`: the open analytic domains of the branches.
* `lambertW`: the branch `W_k` with integer index, using the upper-side convention on cuts.
* `lambertWLower`: the lower-side cut values.
* `wrightOmega`: Wright's omega function with its unwinding-number branch convention.
* `treeT`: the tree T-function on the principal branch.
* `lambertDerivPolynomial`: the derivative polynomials of DLMF 4.13.4_2.

## Main results

* `exists_lambertBranchFamily`, `lambertBranchFamily_unique`: existence and uniqueness of the
  normalized branch family.
* `lambertW_equation`: `W e^W = z` on every branch (DLMF 4.13.1).
* `wrightOmega_equation`, `wrightOmega_equation_principal`: the Wright omega equation
  (DLMF 4.13.1_2).
* `treeT_equation`: the inverse equation of the tree T-function (DLMF 4.13.1_3).

-/

public section

open Complex Filter Set Finset

open scoped Topology Real

noncomputable section

namespace DLMF.Elementary

/-- The principal Lambert branch domain with its square-root cut removed. -/
@[expose]
def lambertPrincipalDomain : Set ℂ :=
  {z | -Real.exp (-1) < z.re ∨ z.im ≠ 0}

/-- Membership in `lambertPrincipalDomain`. -/
theorem mem_lambertPrincipalDomain {z} :
    z ∈ lambertPrincipalDomain ↔ -Real.exp (-1) < z.re ∨ z.im ≠ 0 := Iff.rfl

/-- Analytic and boundary normalization determining every integer Lambert branch. -/
structure LambertBranchFamily where
  /-- Upper-side branch values. -/
  value : ℤ → ℂ → ℂ
  /-- The defining inverse equation. -/
  equation : ∀ k z, z ≠ 0 ∨ k = 0 → value k z * Complex.exp (value k z) = z
  /-- Canonical totalization outside the nonprincipal branch domains. -/
  zero : ∀ k, value k 0 = 0
  /-- Principal-branch holomorphy, including the origin. -/
  principal_analytic : AnalyticOnNhd ℂ (value 0) lambertPrincipalDomain
  /-- Holomorphy of all other branches on the ordinary slit plane. -/
  other_analytic : ∀ k, k ≠ 0 → AnalyticOnNhd ℂ (value k) Complex.slitPlane
  /-- The principal branch is the nonnegative inverse at the positive basepoint. -/
  principal_basepoint : (value 0 1).im = 0 ∧ 0 ≤ (value 0 1).re
  /-- Positive branch indices at the positive basepoint. -/
  positive_basepoint : ∀ k : ℤ, 0 < k →
    (2 * k - 1 : ℝ) * Real.pi < (value k 1).im ∧ (value k 1).im < 2 * k * Real.pi
  /-- Negative branch indices at the positive basepoint. -/
  negative_basepoint : ∀ k : ℤ, k < 0 →
    2 * k * Real.pi < (value k 1).im ∧ (value k 1).im < (2 * k + 1 : ℝ) * Real.pi
  /-- Values on the cut are limits from its upper side. -/
  upper_boundary : ∀ k (x : ℝ), x < 0 →
    Tendsto (value k) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (value k x))

/-- `y ↦ y e^y` is strictly increasing on `[-1, ∞)`. -/
lemma strictMonoOn_mul_exp_Ici_neg_one : StrictMonoOn (fun y : ℝ => y * Real.exp y)
    (Ici (-1)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact (continuous_id.mul Real.continuous_exp).continuousOn
  · intro y hy
    rw [interior_Ici] at hy
    have : deriv (fun y : ℝ => y * Real.exp y) y = (y + 1) * Real.exp y := by
      have := (hasDerivAt_id y).fun_mul (Real.hasDerivAt_exp y)
      simp only [id] at this; rw [this.deriv]; ring
    rw [this]; exact mul_pos (by simp at hy; linarith) (Real.exp_pos _)

/-- `-1/e` is the strict minimum of `y e^y` on the real line. -/
lemma neg_exp_neg_one_lt_mul_exp {y : ℝ} (hy : y ≠ -1) : -Real.exp (-1) < y * Real.exp y :=
    by
  have hu : -(y + 1) ≠ 0 := by intro h; apply hy; linarith
  have h1 := Real.add_one_lt_exp hu
  have he : Real.exp y * Real.exp (-(y + 1)) = Real.exp (-1) := by
    rw [← Real.exp_add]; ring_nf
  have hpos : 0 < Real.exp y := Real.exp_pos _
  nlinarith [Real.exp_pos (-(y+1))]

/-- Local injectivity of `w ↦ w e^w` away from the critical point `-1`. -/
lemma injOn_mul_exp_ball {w₀ : ℂ} (h : 1 + w₀ ≠ 0) :
    ∃ ε > 0, InjOn (fun w : ℂ => w * Complex.exp w) (Metric.ball w₀ ε) := by
  have hf : HasStrictDerivAt (fun w : ℂ => w * Complex.exp w)
      (1 * Complex.exp w₀ + w₀ * Complex.exp w₀) w₀ :=
    (hasStrictDerivAt_id w₀).mul (Complex.hasStrictDerivAt_exp w₀)
  have hne : 1 * Complex.exp w₀ + w₀ * Complex.exp w₀ ≠ 0 := by
    rw [← add_mul]; exact mul_ne_zero h (Complex.exp_ne_zero _)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hf.eventually_left_inverse hne)
  refine ⟨ε, hε, fun a ha b hb hab => ?_⟩
  have ha' := hball ha; have hb' := hball hb
  simp only [mem_ofPred_eq] at ha' hb'
  rw [← ha', ← hb']
  exact congrArg _ hab

/-- The open analytic domain of the branch `k`. -/
@[expose]
def lambertBranchDomain (k : ℤ) : Set ℂ := if k = 0 then lambertPrincipalDomain else
    Complex.slitPlane

/-- The defining equation of `lambertBranchDomain`. -/
theorem lambertBranchDomain_def (k : ℤ) :
    lambertBranchDomain k = if k = 0 then lambertPrincipalDomain else Complex.slitPlane := rfl

/-- The `if`-form of the branch domain hypotheses. -/
lemma ite_mem_iff_mem_lambertBranchDomain (k : ℤ) (z : ℂ) :
    (if k = 0 then z ∈ lambertPrincipalDomain else z ∈ Complex.slitPlane) ↔ z ∈ lambertBranchDomain
        k := by
  unfold lambertBranchDomain; split_ifs <;> rfl

/-- The principal domain is open. -/
lemma isOpen_lambertPrincipalDomain : IsOpen lambertPrincipalDomain :=
  (isOpen_lt continuous_const Complex.continuous_re).union
    (isOpen_ne_fun Complex.continuous_im continuous_const)

/-- Each branch domain is open. -/
lemma isOpen_lambertBranchDomain (k : ℤ) : IsOpen (lambertBranchDomain k) := by
  unfold lambertBranchDomain; split_ifs
  · exact isOpen_lambertPrincipalDomain
  · exact Complex.isOpen_slitPlane

/-- The branch point `-1/e` lies in no branch domain. -/
lemma neg_exp_neg_one_not_mem_lambertBranchDomain (k : ℤ) : ((-Real.exp (-1) : ℝ) : ℂ) ∉
    lambertBranchDomain k := by
  have he : 0 < Real.exp (-1) := Real.exp_pos _
  unfold lambertBranchDomain; split_ifs
  · simp only [lambertPrincipalDomain, mem_ofPred_eq, ofReal_re, ofReal_im, ne_eq,
      not_true_eq_false, or_false, lt_self_iff_false, not_false_eq_true]
  · rw [Complex.mem_slitPlane_iff]
    simp only [ofReal_re, ofReal_im, ne_eq, not_true_eq_false, or_false, not_lt]
    linarith

/-- Two continuous solutions of `w e^w = z` on a preconnected open set either agree everywhere
or nowhere, provided one of them avoids the critical value `-1`. -/
lemma eqOn_or_ne_of_mul_exp_eq {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U) {f g : ℂ → ℂ}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hfe : ∀ z ∈ U, f z * Complex.exp (f z) = z) (hge : ∀ z ∈ U, g z * Complex.exp (g z) = z)
    (hf1 : ∀ z ∈ U, 1 + f z ≠ 0) :
    (∀ z ∈ U, f z = g z) ∨ (∀ z ∈ U, f z ≠ g z) := by
  set u := {z | z ∈ U ∧ f z = g z}
  set v := {z | z ∈ U ∧ f z ≠ g z}
  have hu : IsOpen u := by
    rw [isOpen_iff_mem_nhds]
    rintro z0 ⟨hz0, heq⟩
    obtain ⟨ε, hε, hinj⟩ := injOn_mul_exp_ball (hf1 z0 hz0)
    have hfc := (hf.continuousAt (hU.mem_nhds hz0)).preimage_mem_nhds (Metric.ball_mem_nhds _ hε)
    have hball : Metric.ball (f z0) ε ∈ 𝓝 (g z0) := by
      rw [← heq]; exact Metric.ball_mem_nhds _ hε
    have hgc := (hg.continuousAt (hU.mem_nhds hz0)).preimage_mem_nhds hball
    filter_upwards [hU.mem_nhds hz0, hfc, hgc] with z hz h1 h2
    exact ⟨hz, hinj h1 h2 ((hfe z hz).trans (hge z hz).symm)⟩
  have hv : IsOpen v := by
    rw [isOpen_iff_mem_nhds]
    rintro z0 ⟨hz0, hne⟩
    filter_upwards [hU.mem_nhds hz0, ((hf.continuousAt (hU.mem_nhds hz0)).ne_iff_eventually_ne
      (hg.continuousAt (hU.mem_nhds hz0))).mp hne] with z hz h
    exact ⟨hz, h⟩
  have huv : Disjoint u v := by
    rw [Set.disjoint_left]; rintro z ⟨_, h1⟩ ⟨_, h2⟩; exact h2 h1
  have hsub : U ⊆ u ∪ v := by
    intro z hz; by_cases h : f z = g z
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨hz, h⟩
  by_cases hne : (U ∩ u).Nonempty
  · left
    intro z hz
    exact (hUc.subset_left_of_subset_union hu hv huv hsub hne hz).2
  · right
    intro z hz heq
    exact hne ⟨z, hz, hz, heq⟩

/-- The auxiliary function whose zeros are the imaginary parts of roots of `w e^w = 1`. -/
@[expose]
noncomputable def lambertUnitRootImagFun (y : ℝ) : ℝ := Real.log (-y / Real.sin y) - y * Real.cos y
    / Real.sin y

/-- The defining equation of `lambertUnitRootImagFun`. -/
theorem lambertUnitRootImagFun_def (y : ℝ) :
    lambertUnitRootImagFun y = Real.log (-y / Real.sin y) - y * Real.cos y / Real.sin y := rfl

/-- The derivative of `lambertUnitRootImagFun`, with numerator `(sin y - y cos y)² + y² sin² y`. -/
private lemma hasDerivAt_lambertUnitRootImagFun {y : ℝ} (hy : y ≠ 0) (hs : Real.sin y ≠ 0) :
    HasDerivAt lambertUnitRootImagFun
        (((Real.sin y - y * Real.cos y) ^ 2 + y ^ 2 * Real.sin y ^ 2) /
      (y * Real.sin y ^ 2)) y := by
  have hg : HasDerivAt (fun y => -y / Real.sin y)
      ((-1 * Real.sin y - -y * Real.cos y) / Real.sin y ^ 2) y :=
    ((hasDerivAt_id y).neg.div (Real.hasDerivAt_sin y) hs)
  have hgne : -y / Real.sin y ≠ 0 := div_ne_zero (neg_ne_zero.mpr hy) hs
  have hh : HasDerivAt (fun y => y * Real.cos y / Real.sin y)
      (((1 * Real.cos y + y * -Real.sin y) * Real.sin y - y * Real.cos y * Real.cos y) /
        Real.sin y ^ 2) y :=
    ((hasDerivAt_id y).mul (Real.hasDerivAt_cos y)).div (Real.hasDerivAt_sin y) hs
  refine ((hg.log hgne).sub hh).congr_deriv ?_
  have hc := Real.sin_sq_add_cos_sq y
  field_simp
  ring

/-- Roots of `w e^w = 1` off the real multiples of `π`: the real part is `-y cot y` and
`ψ(y) = 0`. -/
private lemma re_eq_and_lambertUnitRootImagFun_eq_zero {w : ℂ} (hw : w * Complex.exp w = 1)
    (hs : Real.sin w.im ≠ 0) :
    w.re = -w.im * Real.cos w.im / Real.sin w.im ∧ lambertUnitRootImagFun w.im = 0 := by
  set x := w.re; set y := w.im
  have hre := congrArg Complex.re hw
  have him := congrArg Complex.im hw
  simp only [Complex.mul_re, Complex.mul_im, Complex.exp_re, Complex.exp_im, one_re,
    one_im] at hre him
  change x * (Real.exp x * Real.cos y) - y * (Real.exp x * Real.sin y) = 1 at hre
  change x * (Real.exp x * Real.sin y) + y * (Real.exp x * Real.cos y) = 0 at him
  have hex := Real.exp_pos x
  have h1 : x * Real.sin y + y * Real.cos y = 0 := by
    have : Real.exp x * (x * Real.sin y + y * Real.cos y) = 0 := by linear_combination him
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hex.ne'
    · exact h
  have hx : x = -y * Real.cos y / Real.sin y := by
    field_simp; linear_combination h1
  have hc := Real.sin_sq_add_cos_sq y
  have h2 : Real.exp x * (-y / Real.sin y) = 1 := by
    rw [mul_div_assoc', div_eq_iff hs]
    linear_combination (Real.sin y) * hre + (-(Real.exp x) * Real.cos y) * h1 +
      (y * Real.exp x) * hc
  refine ⟨hx, ?_⟩
  have hg : -y / Real.sin y = Real.exp (-x) := by
    rw [Real.exp_neg]; exact eq_inv_of_mul_eq_one_right h2
  unfold lambertUnitRootImagFun
  rw [hg, Real.log_exp, hx]; ring

/-- Uniqueness of the root of `w e^w = 1` in a horizontal strip `mπ < Im w < (m+1)π`. -/
private lemma eq_of_mul_exp_eq_one_of_im_mem_strip (m : ℤ) {w₁ w₂ : ℂ}
    (h₁ : w₁ * Complex.exp w₁ = 1)
    (h₂ : w₂ * Complex.exp w₂ = 1)
    (hy₁ : w₁.im ∈ Ioo (m * π) ((m + 1) * π)) (hy₂ : w₂.im ∈ Ioo (m * π) ((m + 1) * π)) :
    w₁ = w₂ := by
  have hsin : ∀ y ∈ Ioo (m * π) ((m + 1) * π), Real.sin y ≠ 0 := by
    intro y hy h
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h
    rw [← hn] at hy
    obtain ⟨a, b⟩ := hy
    have a' : (m : ℝ) < n := lt_of_mul_lt_mul_right a Real.pi_pos.le
    have b' : (n : ℝ) < m + 1 := lt_of_mul_lt_mul_right b Real.pi_pos.le
    have : m < n := by exact_mod_cast a'
    have : n < m + 1 := by exact_mod_cast b'
    omega
  have hy0 : ∀ y ∈ Ioo (m * π) ((m + 1) * π), y ≠ 0 := by
    intro y hy h; apply hsin y hy; rw [h, Real.sin_zero]
  have hcont : ContinuousOn lambertUnitRootImagFun (Ioo (m * π) ((m + 1) * π)) := fun y hy =>
    (hasDerivAt_lambertUnitRootImagFun (hy0 y hy) (hsin y hy)).continuousAt.continuousWithinAt
  have hinj : InjOn lambertUnitRootImagFun (Ioo (m * π) ((m + 1) * π)) := by
    rcases le_or_gt 0 m with hm | hm
    · have hpos : ∀ y ∈ Ioo (m * π) ((m + 1) * π), 0 < y := fun y hy => by
        have : (0 : ℝ) ≤ m := by exact_mod_cast hm
        have := hy.1; nlinarith [Real.pi_pos]
      refine (strictMonoOn_of_deriv_pos (convex_Ioo _ _) hcont fun y hy => ?_).injOn
      rw [interior_Ioo] at hy
      rw [(hasDerivAt_lambertUnitRootImagFun (hy0 y hy) (hsin y hy)).deriv]
      have h1 := hsin y hy; have h2 := hpos y hy
      have hs2 : 0 < Real.sin y ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h1))
      apply div_pos
      · have : 0 < y ^ 2 * Real.sin y ^ 2 := mul_pos (pow_pos h2 2) hs2
        nlinarith [sq_nonneg (Real.sin y - y * Real.cos y)]
      · exact mul_pos h2 hs2
    · have hneg : ∀ y ∈ Ioo (m * π) ((m + 1) * π), y < 0 := fun y hy => by
        have : (m : ℝ) + 1 ≤ 0 := by exact_mod_cast hm
        have := hy.2; nlinarith [Real.pi_pos]
      refine (strictAntiOn_of_deriv_neg (convex_Ioo _ _) hcont fun y hy => ?_).injOn
      rw [interior_Ioo] at hy
      rw [(hasDerivAt_lambertUnitRootImagFun (hy0 y hy) (hsin y hy)).deriv]
      have h1 := hsin y hy; have h2 := hneg y hy
      have hs2 : 0 < Real.sin y ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h1))
      apply div_neg_of_pos_of_neg
      · have : 0 < y ^ 2 * Real.sin y ^ 2 :=
          mul_pos (lt_of_le_of_ne (sq_nonneg y) (Ne.symm (pow_ne_zero 2 h2.ne))) hs2
        nlinarith [sq_nonneg (Real.sin y - y * Real.cos y)]
      · nlinarith
  obtain ⟨hx₁, hp₁⟩ := re_eq_and_lambertUnitRootImagFun_eq_zero h₁ (hsin _ hy₁)
  obtain ⟨hx₂, hp₂⟩ := re_eq_and_lambertUnitRootImagFun_eq_zero h₂ (hsin _ hy₂)
  have hy : w₁.im = w₂.im := hinj hy₁ hy₂ (hp₁.trans hp₂.symm)
  apply Complex.ext
  · rw [hx₁, hx₂, hy]
  · exact hy

/-- Every branch family satisfies the inverse equation on the analytic domains. -/
private lemma lambertBranchFamily_value_mul_exp (F : LambertBranchFamily) {k : ℤ} {z : ℂ}
    (hz : z ∈ lambertBranchDomain k) :
    F.value k z * Complex.exp (F.value k z) = z := by
  apply F.equation
  unfold lambertBranchDomain at hz; split_ifs at hz with h
  · exact Or.inr h
  · exact Or.inl (Complex.slitPlane_ne_zero hz)

/-- Branch families avoid the critical value `-1` on the analytic domains. -/
private lemma lambertBranchFamily_one_add_value_ne_zero (F : LambertBranchFamily) {k : ℤ} {z : ℂ}
    (hz : z ∈ lambertBranchDomain k) :
    1 + F.value k z ≠ 0 := by
  intro h
  have hW : F.value k z = -1 := by linear_combination h
  have := lambertBranchFamily_value_mul_exp F hz
  rw [hW] at this
  apply neg_exp_neg_one_not_mem_lambertBranchDomain k
  convert hz using 1
  rw [← this]; push_cast; ring

/-- Continuity of each branch on its analytic domain. -/
private lemma continuousOn_lambertBranchFamily_value (F : LambertBranchFamily) (k : ℤ) :
    ContinuousOn (F.value k) (lambertBranchDomain k) := by
  unfold lambertBranchDomain; split_ifs with h
  · subst h; exact F.principal_analytic.continuousOn
  · exact (F.other_analytic k h).continuousOn

/-- Each branch domain is preconnected. -/
private lemma isPreconnected_lambertBranchDomain (k : ℤ) : IsPreconnected (lambertBranchDomain k) :=
    by
  unfold lambertBranchDomain; split_ifs
  · have hstar : StarConvex ℝ 0 lambertPrincipalDomain := by
      intro y hy a b ha hb hab
      simp only [smul_zero, zero_add]
      rcases hb.lt_or_eq with hb' | hb'
      · rcases hy with h | h
        · left
          have : (b • y).re = b * y.re := by simp
          rw [this]
          rcases le_or_gt 0 y.re with h0 | h0
          · nlinarith [Real.exp_pos (-1)]
          · nlinarith
        · right; simp [hb'.ne', h]
      · rw [← hb']; left; simp [Real.exp_pos]
    exact (hstar.isPathConnected (by left; simp [Real.exp_pos])).isConnected.isPreconnected
  · exact (Complex.starConvex_one_slitPlane.isPathConnected
      (by simp [Complex.mem_slitPlane_iff])).isConnected.isPreconnected

/-- The basepoint `1` lies in every branch domain. -/
private lemma one_mem_lambertBranchDomain (k : ℤ) : (1 : ℂ) ∈ lambertBranchDomain k := by
  unfold lambertBranchDomain; split_ifs
  · left; simp only [one_re]; linarith [Real.exp_pos (-1)]
  · simp [Complex.mem_slitPlane_iff]

/-- Two branch families agree at the basepoint `1`. -/
private lemma lambertBranchFamily_value_one_eq (F G : LambertBranchFamily) (k : ℤ) : F.value k 1 =
    G.value k 1 := by
  have hF := lambertBranchFamily_value_mul_exp F (one_mem_lambertBranchDomain k)
  have hG := lambertBranchFamily_value_mul_exp G (one_mem_lambertBranchDomain k)
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · apply eq_of_mul_exp_eq_one_of_im_mem_strip (2 * k) hF hG
    · have := F.negative_basepoint k hk; push_cast; constructor <;> linarith [this.1, this.2]
    · have := G.negative_basepoint k hk; push_cast; constructor <;> linarith [this.1, this.2]
  · obtain ⟨hFi, hFr⟩ := F.principal_basepoint
    obtain ⟨hGi, hGr⟩ := G.principal_basepoint
    have hFw : F.value 0 1 = ((F.value 0 1).re : ℂ) := Complex.ext (by simp) (by simpa using hFi)
    have hGw : G.value 0 1 = ((G.value 0 1).re : ℂ) := Complex.ext (by simp) (by simpa using hGi)
    have eF : (F.value 0 1).re * Real.exp (F.value 0 1).re = 1 := by
      rw [hFw, ← Complex.ofReal_exp, ← Complex.ofReal_mul] at hF; exact_mod_cast hF
    have eG : (G.value 0 1).re * Real.exp (G.value 0 1).re = 1 := by
      rw [hGw, ← Complex.ofReal_exp, ← Complex.ofReal_mul] at hG; exact_mod_cast hG
    have := strictMonoOn_mul_exp_Ici_neg_one.injOn (Set.mem_Ici.mpr (by linarith))
        (Set.mem_Ici.mpr (by linarith))
      (eF.trans eG.symm)
    rw [hFw, hGw, this]
  · apply eq_of_mul_exp_eq_one_of_im_mem_strip (2 * k - 1) hF hG
    · have := F.positive_basepoint k hk; push_cast; constructor <;> linarith [this.1, this.2]
    · have := G.positive_basepoint k hk; push_cast; constructor <;> linarith [this.1, this.2]

/-- The branch family built from the inverse of `w + log w` (see
`DLMF.Elementary.LambertW.BranchConstruction`). -/
@[expose]
def lambertConstructedFamily : LambertBranchFamily where
  value := lambertBranchValue
  equation := lambertBranchValue_mul_exp
  zero := lambertBranchValue_zero_right
  principal_analytic := DifferentiableOn.analyticOnNhd
    (fun _ hz => (differentiableAt_lambertBranchValue_zero hz).differentiableWithinAt)
    isOpen_lambertPrincipalDomain
  other_analytic := fun k _ => DifferentiableOn.analyticOnNhd
    (fun _ hz => (differentiableAt_lambertBranchValue_of_mem_slitPlane k
      hz).differentiableWithinAt) isOpen_slitPlane
  principal_basepoint := (lambertBranchValue_one 0).1 rfl
  positive_basepoint := fun k hk => (lambertBranchValue_one k).2.1 hk
  negative_basepoint := fun k hk => (lambertBranchValue_one k).2.2 hk
  upper_boundary := fun k _ hx => tendsto_lambertBranchValue_upper k hx

/-- Existence of the normalized integer branch family (4.13, defining prose). -/
theorem exists_lambertBranchFamily : Nonempty LambertBranchFamily :=
  ⟨lambertConstructedFamily⟩

/-- Uniqueness of the normalized branches, including the declared totalization. -/
theorem lambertBranchFamily_unique (F G : LambertBranchFamily) : F.value = G.value := by
  funext k
  -- agreement on the analytic domain
  have hdom : ∀ z ∈ lambertBranchDomain k, F.value k z = G.value k z := by
    rcases eqOn_or_ne_of_mul_exp_eq (isOpen_lambertBranchDomain k)
        (isPreconnected_lambertBranchDomain k)
      (continuousOn_lambertBranchFamily_value F k) (continuousOn_lambertBranchFamily_value G k)
      (fun z hz => lambertBranchFamily_value_mul_exp F hz)
          (fun z hz => lambertBranchFamily_value_mul_exp G hz)
      (fun z hz => lambertBranchFamily_one_add_value_ne_zero F hz) with h | h
    · exact h
    · exact absurd (lambertBranchFamily_value_one_eq F G k) (h 1 (one_mem_lambertBranchDomain k))
  have hupper : ∀ z : ℂ, 0 < z.im → z ∈ lambertBranchDomain k := by
    intro z hz
    unfold lambertBranchDomain; split_ifs
    · right; exact hz.ne'
    · exact Complex.mem_slitPlane_iff.mpr (Or.inr hz.ne')
  -- agreement on the negative real axis via upper boundary values
  have hcut : ∀ x : ℝ, x < 0 → F.value k x = G.value k x := by
    intro x hx
    have hne : (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)).NeBot := by
      apply mem_closure_iff_nhdsWithin_neBot.mp
      rw [Complex.closure_setOfPred_lt_im]; simp
    have h1 := F.upper_boundary k x hx
    have h2 := G.upper_boundary k x hx
    have h1' : Tendsto (G.value k) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (F.value k x)) := by
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact hdom z (hupper z hz)
    exact tendsto_nhds_unique h1' h2
  funext z
  by_cases hz : z ∈ lambertBranchDomain k
  · exact hdom z hz
  · have him : z.im = 0 := by
      by_contra h
      apply hz; unfold lambertBranchDomain; split_ifs
      · right; exact h
      · exact Complex.mem_slitPlane_iff.mpr (Or.inr h)
    have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
    rcases lt_trichotomy z.re 0 with hneg | hzero | hpos
    · rw [hz']; exact hcut _ hneg
    · have : z = 0 := by rw [hz', hzero]; simp
      rw [this, F.zero, G.zero]
    · exfalso; apply hz; unfold lambertBranchDomain; split_ifs
      · left; linarith [Real.exp_pos (-1)]
      · exact Complex.mem_slitPlane_iff.mpr (Or.inl hpos)

/-- The Lambert W branch with integer index, using the upper-side convention on cuts. -/
@[expose]
def lambertW (k : ℤ) (z : ℂ) : ℂ :=
  (Classical.choice exists_lambertBranchFamily).value k z

/-- The defining equation of `lambertW`. -/
theorem lambertW_def (k : ℤ) (z : ℂ) :
    lambertW k z = (Classical.choice exists_lambertBranchFamily).value k z := rfl

/-- The branches agree with the constructed values `lambertBranchValue`. -/
lemma lambertW_eq_lambertBranchValue : lambertW = lambertBranchValue := by
  funext k z
  exact congrFun (congrFun (lambertBranchFamily_unique _ lambertConstructedFamily) k) z

/-- Lower-side cut values; away from the cut this agrees with analytic continuation. -/
@[expose]
def lambertWLower (k : ℤ) (z : ℂ) : ℂ := star (lambertW (-k) (star z))

/-- The defining equation of `lambertWLower`. -/
theorem lambertWLower_def (k : ℤ) (z : ℂ) :
    lambertWLower k z = star (lambertW (-k) (star z)) := rfl

/-- Wright omega with its unwinding-number branch convention. -/
@[expose]
def wrightOmega (z : ℂ) : ℂ :=
  lambertW ⌈(z.im - Real.pi) / (2 * Real.pi)⌉ (Complex.exp z)

/-- The defining equation of `wrightOmega`. -/
theorem wrightOmega_def (z : ℂ) :
    wrightOmega z = lambertW ⌈(z.im - Real.pi) / (2 * Real.pi)⌉ (Complex.exp z) := rfl

/-- The tree T-function on the principal branch. -/
@[expose]
def treeT (z : ℂ) : ℂ := -lambertW 0 (-z)

/-- The defining equation of `treeT`. -/
theorem treeT_def (z : ℂ) :
    treeT z = -lambertW 0 (-z) := rfl

/-- The Lambert inverse equation on every valid branch. -/
@[dlmf 4.13.E1]
theorem lambertW_equation (k : ℤ) (z : ℂ) (hz : z ≠ 0 ∨ k = 0) :
    lambertW k z * Complex.exp (lambertW k z) = z :=
  (Classical.choice exists_lambertBranchFamily).equation k z hz

/-- Derivative polynomials, given by their full recurrence (4.13.4_2). -/
@[expose,
  dlmf 4.13.E4_2]
def lambertDerivPolynomial : ℕ → Polynomial ℂ
  | 0 => 1
  | n + 1 => (1 + Polynomial.X) * (lambertDerivPolynomial n).derivative +
      (1 - Polynomial.C (n + 1 : ℂ) * (Polynomial.X + 3)) * lambertDerivPolynomial n

/-- The Wright omega equation with the closed logarithm on cut values. -/
@[dlmf 4.13.E1_2]
theorem wrightOmega_equation (z : ℂ) : ∃ l ∈ closedLogValues (wrightOmega z), wrightOmega z + l =
    z := by
  have hW : wrightOmega z = lambertBranchValue ⌈(z.im - π) / (2 * π)⌉ (Complex.exp z) := by
    rw [wrightOmega, lambertW_eq_lambertBranchValue]
  rcases lambertBranchValue_unwinding z with ⟨hS, hg⟩ | ⟨him, hre, hz⟩
  · rw [← hW] at hS hg
    refine ⟨Complex.log (wrightOmega z), ⟨Complex.exp_log (slitPlane_ne_zero hS), ?_⟩, hg⟩
    rw [Complex.log_im]; exact abs_arg_le_pi _
  · rw [← hW] at him hre
    have he := lambertW_equation ⌈(z.im - π) / (2 * π)⌉ (Complex.exp z)
      (Or.inl (Complex.exp_ne_zero z))
    rw [← wrightOmega] at he
    refine ⟨z - wrightOmega z, ⟨?_, ?_⟩, by ring⟩
    · rw [Complex.exp_sub, ← he]; field_simp
    · rw [sub_im, him, sub_zero, hz]

/-- The usual principal logarithm form whenever omega lies off its logarithm cut. -/
@[dlmf 4.13.E1_2]
theorem wrightOmega_equation_principal {z : ℂ} (hz : wrightOmega z ∈ Complex.slitPlane) :
    wrightOmega z + Complex.log (wrightOmega z) = z := by
  have hW : wrightOmega z = lambertBranchValue ⌈(z.im - π) / (2 * π)⌉ (Complex.exp z) := by
    rw [wrightOmega, lambertW_eq_lambertBranchValue]
  rcases lambertBranchValue_unwinding z with ⟨-, hg⟩ | ⟨him, hre, -⟩
  · rw [← hW] at hg; exact hg
  · rw [← hW] at him hre
    rcases mem_slitPlane_iff.mp hz with h | h
    · linarith
    · exact absurd him h

/-- The tree T-function satisfies its inverse equation. -/
@[dlmf 4.13.E1_3]
theorem treeT_equation (z : ℂ) : treeT z * Complex.exp (-treeT z) = z := by
  have := lambertW_equation 0 (-z) (Or.inr rfl)
  simp only [treeT, neg_neg]
  linear_combination -this

end DLMF.Elementary
end
end
