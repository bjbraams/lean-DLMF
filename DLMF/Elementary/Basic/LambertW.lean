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
public import DLMF.Elementary.Basic.LambertWDomains

/-!
# The Lambert W function

This file proves the special values, real branches, analyticity, inverse properties and
derivatives of the integer branches of the Lambert W function (DLMF §4.13). The branch domains,
the definitions of `lambertW`, `wrightOmega` and `treeT` and their defining equations live in
`DLMF.Elementary.Basic.LambertWDomains`.

## Main results

* `lambertW_special_values`: exact values (DLMF 4.13.2).
* `lambertW_real_nonnegative`, `lambertW_real_two_solutions`, `lambertW_principal_real`: the
  real branches.
* `lambertW_principal_analytic`, `lambertW_other_analytic`: holomorphy on the branch domains.
* `lambertW_exp_inverse`, `lambertW_lower_exp_inverse`: inverses of `x e^x`
  (DLMF 4.13.3_1–4.13.3_2).
* `hasDerivAt_lambertW_of_mem`, `deriv_lambertW_eq_div`: the derivative (DLMF 4.13.4).
* `lambertW_iteratedDeriv`, `lambertDerivPolynomial_natDegree`: higher derivatives
  (DLMF 4.13.4_1–4.13.4_2).

## Implementation notes

A branch family is characterized by the inverse equation, analytic continuation, branch indexing
at `1` and upper boundary limits; `lambertW` is chosen from the family whose existence is the
theorem `exists_lambertBranchFamily`, proved by the construction in
`DLMF.Elementary.Basic.LambertWConstruction`. The expansion coefficients and the asymptotics are
in `DLMF.Elementary.LambertW.Asymptotics` and `DLMF.Elementary.LambertW.Series`. Lower cut
values are separate. Nonprincipal branches at zero are totalized to zero, outside all assertions
for those branches. The Wright omega equation uses DLMF's closed logarithm at its cut values.
-/

public section

open Complex Filter Set Finset

open scoped Topology Real

noncomputable section

namespace DLMF.Elementary

/-- A real point lies in the principal domain iff it exceeds `-1/e`. -/
private lemma ofReal_mem_lambertPrincipalDomain_iff {x : ℝ} : (x : ℂ) ∈ lambertPrincipalDomain ↔
    -Real.exp (-1) < x := by
  simp [lambertPrincipalDomain]

/-- On `(-1/e, ∞)` the principal branch is real and larger than `-1`. -/
lemma im_lambertW_zero_ofReal_and_neg_one_lt_re {x : ℝ} (hx : -Real.exp (-1) < x) :
    (lambertW 0 x).im = 0 ∧ -1 < (lambertW 0 x).re := by
  set a := -Real.exp (-1)
  have hcont : ∀ x : ℝ, a < x → ContinuousAt (fun x : ℝ => lambertW 0 x) x := fun x hx =>
    (((Classical.choice exists_lambertBranchFamily).principal_analytic _
        (ofReal_mem_lambertPrincipalDomain_iff.mpr hx)).continuousAt).comp
      Complex.continuous_ofReal.continuousAt
  set u := {x : ℝ | a < x ∧ (lambertW 0 x).im = 0 ∧ -1 < (lambertW 0 x).re}
  set v := {x : ℝ | a < x ∧ ((lambertW 0 x).im ≠ 0 ∨ (lambertW 0 x).re < -1)}
  have hv : IsOpen v := by
    rw [isOpen_iff_mem_nhds]
    intro x0 hx0
    have hO : IsOpen {w : ℂ | w.im ≠ 0 ∨ w.re < -1} :=
      (isOpen_ne_fun Complex.continuous_im continuous_const).union
        (isOpen_lt Complex.continuous_re continuous_const)
    filter_upwards [Ioi_mem_nhds hx0.1, (hcont x0 hx0.1).preimage_mem_nhds
      (hO.mem_nhds hx0.2)] with x h1 h2
    exact ⟨h1, h2⟩
  have hu : IsOpen u := by
    rw [isOpen_iff_mem_nhds]
    intro x0 hx0
    obtain ⟨hax, him, hre⟩ := hx0
    set w0 := lambertW 0 x0
    have h1 : 1 + w0 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    obtain ⟨ε, hε, hinj⟩ := injOn_mul_exp_ball h1
    set ε' := min ε (w0.re + 1)
    have hε' : 0 < ε' := lt_min hε (by linarith)
    filter_upwards [Ioi_mem_nhds hax, (hcont x0 hax).preimage_mem_nhds
      (Metric.ball_mem_nhds w0 hε')] with x hxa hball
    simp only [Set.mem_preimage, Metric.mem_ball] at hball
    have hw0 : (starRingEnd ℂ) w0 = w0 := Complex.conj_eq_iff_im.mpr him
    have hc : dist ((starRingEnd ℂ) (lambertW 0 x)) w0 < ε' := by
      rw [dist_eq_norm, ← hw0, ← map_sub, Complex.norm_conj, ← dist_eq_norm]; exact hball
    have hmem : (x : ℂ) ∈ lambertPrincipalDomain := ofReal_mem_lambertPrincipalDomain_iff.mpr hxa
    have heq := lambertW_equation 0 x (Or.inr rfl)
    have hconj : (starRingEnd ℂ) (lambertW 0 x) * Complex.exp ((starRingEnd ℂ) (lambertW 0 x)) =
        lambertW 0 x * Complex.exp (lambertW 0 x) := by
      rw [Complex.exp_conj, ← map_mul, heq, Complex.conj_ofReal]
    have hself := hinj (Metric.mem_ball.mpr (lt_of_lt_of_le hc (min_le_left _ _)))
      (Metric.mem_ball.mpr (lt_of_lt_of_le hball (min_le_left _ _))) hconj
    refine ⟨hxa, Complex.conj_eq_iff_im.mp hself, ?_⟩
    have := (Complex.abs_re_le_norm (lambertW 0 x - w0)).trans_lt
      ((dist_eq_norm _ _).symm.trans_lt (lt_of_lt_of_le hball (min_le_right _ _)))
    rw [Complex.sub_re, abs_lt] at this
    linarith
  have huv : Disjoint u v := by
    rw [Set.disjoint_left]
    rintro x ⟨_, h1, h2⟩ ⟨_, h3⟩
    rcases h3 with h3 | h3
    · exact h3 h1
    · linarith
  have hsub : Ioi a ⊆ u ∪ v := by
    intro x hx
    by_cases him : (lambertW 0 x).im = 0
    · rcases lt_trichotomy (lambertW 0 x).re (-1) with h | h | h
      · exact Or.inr ⟨hx, Or.inr h⟩
      · exfalso
        have hW : lambertW 0 x = -1 := Complex.ext (by simpa using h) (by simpa using him)
        have heq := lambertW_equation 0 x (Or.inr rfl)
        rw [hW] at heq
        have : ((-1 * Real.exp (-1) : ℝ) : ℂ) = (x : ℂ) := by push_cast; exact heq
        have := Complex.ofReal_injective this
        simp only [Set.mem_Ioi] at hx; linarith
      · exact Or.inl ⟨hx, him, h⟩
    · exact Or.inr ⟨hx, Or.inl him⟩
  have h1 : (1 : ℝ) ∈ Ioi a ∩ u := by
    have hb := (Classical.choice exists_lambertBranchFamily).principal_basepoint
    have ha : a < 1 := by simp only [a]; linarith [Real.exp_pos (-1)]
    refine ⟨ha, ha, ?_, ?_⟩
    · simpa [lambertW] using hb.1
    · have := hb.2; simp only [lambertW, Complex.ofReal_one]; linarith
  have := isPreconnected_Ioi.subset_left_of_subset_union hu hv huv hsub ⟨1, h1⟩ hx
  exact ⟨this.2.1, this.2.2⟩

/-- On `(-1/e, ∞)` the principal branch is the real inverse of `y e^y` on `(-1, ∞)`. -/
private lemma lambertW_zero_ofReal_eq_re {x : ℝ} (hx : -Real.exp (-1) < x) :
    lambertW 0 x = ((lambertW 0 x).re : ℂ) ∧ -1 < (lambertW 0 x).re ∧
      (lambertW 0 x).re * Real.exp (lambertW 0 x).re = x := by
  obtain ⟨him, hre⟩ := im_lambertW_zero_ofReal_and_neg_one_lt_re hx
  have hW : lambertW 0 x = ((lambertW 0 x).re : ℂ) := Complex.ext (by simp) (by simpa using him)
  refine ⟨hW, hre, ?_⟩
  have heq := lambertW_equation 0 x (Or.inr rfl)
  rw [hW, ← Complex.ofReal_exp, ← Complex.ofReal_mul] at heq
  exact_mod_cast heq

/-- The principal inverse of `y e^y` for `y > -1`. -/
private lemma lambertW_zero_mul_exp {y : ℝ} (hy : -1 < y) : lambertW 0 ((y * Real.exp y : ℝ) : ℂ) =
    y := by
  have hx : -Real.exp (-1) < y * Real.exp y := neg_exp_neg_one_lt_mul_exp (by linarith)
  obtain ⟨hW, hre, heq⟩ := lambertW_zero_ofReal_eq_re hx
  have : (lambertW 0 ↑(y * Real.exp y)).re = y :=
    strictMonoOn_mul_exp_Ici_neg_one.injOn (Set.mem_Ici.mpr hre.le) (Set.mem_Ici.mpr hy.le) heq
  rw [hW, this]

/-- The principal branch at the branch point, from the upper boundary normalization. -/
private lemma lambertW_zero_neg_exp_neg_one : lambertW 0 ((-Real.exp (-1) : ℝ) : ℂ) = -1 := by
  set a : ℝ := -Real.exp (-1)
  have hb := (Classical.choice exists_lambertBranchFamily).upper_boundary 0 a
    (by simp only [a]; linarith [Real.exp_pos (-1)])
  change Tendsto (lambertW 0) _ (𝓝 (lambertW 0 a)) at hb
  rw [Metric.tendsto_nhdsWithin_nhds] at hb
  set L := lambertW 0 a
  refine eq_of_forall_dist_le fun ε3 hε3 => ?_
  set ε := ε3 / 3
  have hε : 0 < ε := by positivity
  obtain ⟨δ, hδ, hL⟩ := hb ε hε
  -- a real point close to the branch point with value close to `-1`
  have hfc : ContinuousAt (fun y : ℝ => y * Real.exp y) (-1) :=
    (continuous_id.mul Real.continuous_exp).continuousAt
  obtain ⟨η, hη, hfη⟩ := Metric.continuousAt_iff.mp hfc (δ / 2) (by positivity)
  set t := min η ε / 2
  have ht : 0 < t := by positivity
  have htη : t < η := by have := min_le_left η ε; simp only [t]; linarith
  have htε : t < ε := by have := min_le_right η ε; simp only [t]; linarith
  set y := -1 + t
  set x := y * Real.exp y
  have hxa : dist x a < δ / 2 := by
    have := hfη (x := y) (by simp only [y, Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
    simpa [a, x] using this
  have hxa' : a < x := neg_exp_neg_one_lt_mul_exp (by simp only [y]; linarith)
  have hWx : lambertW 0 x = y := lambertW_zero_mul_exp (by simp only [y]; linarith)
  -- move into the upper half-plane
  have hcx : ContinuousAt (lambertW 0) (x : ℂ) :=
    ((Classical.choice exists_lambertBranchFamily).principal_analytic _
        (ofReal_mem_lambertPrincipalDomain_iff.mpr hxa')).continuousAt
  obtain ⟨δ', hδ', hW'⟩ := Metric.continuousAt_iff.mp hcx ε hε
  set s := min δ' (δ / 2) / 2
  have hs : 0 < s := by positivity
  have hsδ' : s < δ' := by have := min_le_left δ' (δ / 2); simp only [s]; linarith
  have hsδ : s < δ / 2 := by have := min_le_right δ' (δ / 2); simp only [s]; linarith
  set z : ℂ := x + s * I
  have hzx : dist z x < δ' := by
    simp only [z, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]; exact hsδ'
  have hzim : 0 < z.im := by simp [z, hs]
  have hza : dist z a < δ := by
    have h1 : dist z x = s := by
      simp only [z, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    have h2 : dist (x : ℂ) (a : ℂ) = dist x a := by rw
                                                      [dist_eq_norm, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs,
      Real.dist_eq]
    calc dist z a ≤ dist z x + dist (x : ℂ) a := dist_triangle _ _ _
      _ < δ := by rw [h1, h2]; linarith
  have e1 := hL hzim hza
  have e2 := hW' hzx
  rw [hWx] at e2
  have e3 : dist ((y : ℝ) : ℂ) (-1) = t := by
    rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by simp, dist_eq_norm, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    simp only [y]; rw [show -1 + t - -1 = t by ring, abs_of_pos ht]
  calc dist L (-1) ≤ dist L (lambertW 0 z) + dist (lambertW 0 z) (y : ℂ) + dist (y : ℂ) (-1) :=
        dist_triangle4 _ _ _ _
    _ ≤ ε3 := by rw [dist_comm L, e3]; simp only [ε] at *; linarith

/-- Exact branch-point, origin and exponential values, including both real lower branches. -/
@[dlmf 4.13.E2]
theorem lambertW_special_values  :
    lambertW 0 (-Real.exp (-1)) = -1 ∧
    lambertWLower 1 (-Real.exp (-1)) = -1 ∧
    lambertW (-1) (-Real.exp (-1)) = -1 ∧
    lambertW 0 0 = 0 ∧ lambertW 0 (Real.exp 1) = 1 := by
  have h0 : lambertW 0 (-(Real.exp (-1) : ℂ)) = -1 := by
    have := lambertW_zero_neg_exp_neg_one; rwa [ofReal_neg] at this
  have h1 : lambertW (-1) (-(Real.exp (-1) : ℂ)) = -1 := by
    have := lambertBranchValue_neg_one_mul_exp (le_refl (-1 : ℝ))
    rw [lambertW_eq_lambertBranchValue]
    convert this using 2 <;> push_cast <;> ring
  refine ⟨h0, ?_, h1, ?_, ?_⟩
  · simp only [lambertWLower, star_neg, Complex.star_def, Complex.conj_ofReal]
    rw [h1]; simp
  · rw [lambertW_eq_lambertBranchValue]; exact lambertBranchValue_zero_right 0
  · have := lambertW_zero_mul_exp (y := 1) (by norm_num)
    simpa using this

/-- On the nonnegative axis there is exactly one real solution, increasing and nonnegative. -/
theorem lambertW_real_nonnegative  :
    StrictMonoOn (fun x : ℝ => (lambertW 0 x).re) (Ici 0) ∧
    ∀ x : ℝ, 0 ≤ x → (lambertW 0 x).im = 0 ∧ 0 ≤ (lambertW 0 x).re ∧
      ∀ y : ℝ, y * Real.exp y = x ↔ (y : ℂ) = lambertW 0 x := by
  have hpos : ∀ x : ℝ, 0 ≤ x → -Real.exp (-1) < x := fun x hx => by
    linarith [Real.exp_pos (-1)]
  -- the real part is nonnegative on the nonnegative axis
  have hnn : ∀ x : ℝ, 0 ≤ x → 0 ≤ (lambertW 0 x).re := by
    intro x hx
    obtain ⟨_, _, heq⟩ := lambertW_zero_ofReal_eq_re (hpos x hx)
    by_contra h
    replace h := not_le.mp h
    have : (lambertW 0 x).re * Real.exp (lambertW 0 x).re < 0 :=
      mul_neg_of_neg_of_pos h (Real.exp_pos _)
    linarith
  have hiff : ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, y * Real.exp y = x ↔ (y : ℂ) = lambertW 0 x := by
    intro x hx y
    obtain ⟨hW, hre, heq⟩ := lambertW_zero_ofReal_eq_re (hpos x hx)
    constructor
    · intro hy
      have hy0 : 0 ≤ y := by
        by_contra h; replace h := not_le.mp h
        have : y * Real.exp y < 0 := mul_neg_of_neg_of_pos h (Real.exp_pos _)
        linarith
      rw [← hy]; exact (lambertW_zero_mul_exp (by linarith)).symm
    · intro hy
      have : (lambertW 0 x).re = y := by rw [← hy]; simp
      rw [← this]; exact heq
  refine ⟨fun x1 hx1 x2 hx2 hlt => ?_, fun x hx =>
      ⟨(im_lambertW_zero_ofReal_and_neg_one_lt_re (hpos x hx)).1,
    hnn x hx, hiff x hx⟩⟩
  obtain ⟨_, _, h1⟩ := lambertW_zero_ofReal_eq_re (hpos x1 hx1)
  obtain ⟨_, _, h2⟩ := lambertW_zero_ofReal_eq_re (hpos x2 hx2)
  have m1 := hnn x1 hx1; have m2 := hnn x2 hx2
  rw [← strictMonoOn_mul_exp_Ici_neg_one.lt_iff_lt (Set.mem_Ici.mpr (by linarith))
      (Set.mem_Ici.mpr (by linarith))]
  simp only
  rw [h1, h2]; exact hlt

/-- The two real branches on the negative interval have opposite monotonicities. -/
theorem lambertW_real_two_solutions  :
    StrictMonoOn (fun x : ℝ => (lambertW 0 x).re) (Ioo (-Real.exp (-1)) 0) ∧
    StrictAntiOn (fun x : ℝ => (lambertW (-1) x).re) (Ioo (-Real.exp (-1)) 0) ∧
    ∀ x : ℝ, x ∈ Ioo (-Real.exp (-1)) 0 →
      (lambertW 0 x).im = 0 ∧ (lambertW (-1) x).im = 0 ∧
      -1 < (lambertW 0 x).re ∧ (lambertW (-1) x).re < -1 ∧
      lambertWLower 1 x = lambertW (-1) x ∧
      ∀ y : ℝ, y * Real.exp y = x ↔
        (y : ℂ) = lambertW 0 x ∨ (y : ℂ) = lambertW (-1) x := by
  have hlow : ∀ x ∈ Ioo (-Real.exp (-1)) 0, lambertW (-1) x = lambertRealLower x ∧
      lambertRealLower x < -1 ∧ lambertRealLower x * Real.exp (lambertRealLower x) = x := by
    intro x hx
    obtain ⟨h1, h2⟩ := lambertRealLower_spec hx.1.le hx.2
    refine ⟨by rw [lambertW_eq_lambertBranchValue]; exact (lambertBranchValue_zero_ofReal
      hx.1.le hx.2).2, lt_of_le_of_ne h1 fun h => ?_, h2⟩
    rw [h] at h2; have := hx.1; simp at h2; linarith
  refine ⟨fun x1 hx1 x2 hx2 hlt => ?_, fun x1 hx1 x2 hx2 hlt => ?_, fun x hx => ?_⟩
  · obtain ⟨_, r1, e1⟩ := lambertW_zero_ofReal_eq_re hx1.1
    obtain ⟨_, r2, e2⟩ := lambertW_zero_ofReal_eq_re hx2.1
    rw [← strictMonoOn_mul_exp_Ici.lt_iff_lt (mem_Ici.mpr r1.le) (mem_Ici.mpr r2.le)]
    rw [e1, e2]; exact hlt
  · obtain ⟨w1, l1, e1⟩ := hlow x1 hx1
    obtain ⟨w2, l2, e2⟩ := hlow x2 hx2
    simp only [w1, w2, ofReal_re]
    rw [← strictAntiOn_mul_exp_Iic.lt_iff_gt (mem_Iic.mpr l1.le) (mem_Iic.mpr l2.le)]
    rw [e1, e2]; exact hlt
  · obtain ⟨w1, l1, e1⟩ := hlow x hx
    obtain ⟨hW, r0, e0⟩ := lambertW_zero_ofReal_eq_re hx.1
    refine ⟨(im_lambertW_zero_ofReal_and_neg_one_lt_re hx.1).1, by rw [w1]; simp, r0,
      by rw [w1]; simpa using l1, ?_, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
    · simp only [lambertWLower, Complex.star_def, Complex.conj_ofReal]
      rw [w1, Complex.conj_ofReal]
    · rcases le_or_gt (-1) y with h | h
      · left
        rw [hW]; congr 1
        exact strictMonoOn_mul_exp_Ici.injOn (mem_Ici.mpr h) (mem_Ici.mpr r0.le)
          (hy.trans e0.symm)
      · right
        rw [w1]; congr 1
        exact strictAntiOn_mul_exp_Iic.injOn (mem_Iic.mpr h.le) (mem_Iic.mpr l1.le)
          (hy.trans e1.symm)
    · rcases hy with hy | hy
      · rw [hW] at hy
        rw [Complex.ofReal_injective hy]; exact e0
      · rw [w1] at hy
        rw [Complex.ofReal_injective hy]; exact e1

/-- Principal-branch holomorphy on the full square-root slit domain. -/
theorem lambertW_principal_analytic  : AnalyticOnNhd ℂ (lambertW 0) lambertPrincipalDomain := by
  exact (Classical.choice exists_lambertBranchFamily).principal_analytic

/-- Every nonprincipal branch is holomorphic on the logarithm slit plane. -/
theorem lambertW_other_analytic (k : ℤ) (hk : k ≠ 0) : AnalyticOnNhd ℂ (lambertW k)
    Complex.slitPlane := by
  exact (Classical.choice exists_lambertBranchFamily).other_analytic k hk

/-- Each branch is analytic on its domain. -/
private lemma analyticOnNhd_lambertW (k : ℤ) : AnalyticOnNhd ℂ (lambertW k)
    (lambertBranchDomain k) := by
  unfold lambertBranchDomain; split_ifs with h
  · subst h; exact lambertW_principal_analytic
  · exact lambertW_other_analytic k h

/-- The inverse equation holds throughout each branch domain. -/
lemma lambertW_mul_exp_lambertW {k : ℤ} {z : ℂ} (hz : z ∈ lambertBranchDomain k) :
    lambertW k z * Complex.exp (lambertW k z) = z := by
  apply lambertW_equation
  unfold lambertBranchDomain at hz; split_ifs at hz with h
  · exact Or.inr h
  · exact Or.inl (Complex.slitPlane_ne_zero hz)

/-- `1 + W_k(z) ≠ 0` on each branch domain. -/
lemma one_add_lambertW_ne_zero {k : ℤ} {z : ℂ} (hz : z ∈ lambertBranchDomain k) : 1 + lambertW k z ≠
    0 := by
  intro h
  have hW : lambertW k z = -1 := by linear_combination h
  have := lambertW_mul_exp_lambertW hz
  rw [hW] at this
  apply neg_exp_neg_one_not_mem_lambertBranchDomain k
  convert hz using 1
  rw [← this]; push_cast; ring

/-- Branch values at nonzero arguments are nonzero. -/
lemma lambertW_ne_zero {k : ℤ} {z : ℂ} (hz : z ∈ lambertBranchDomain k) (hne : z ≠ 0) :
    lambertW k z ≠ 0 := by
  intro h; have := lambertW_mul_exp_lambertW hz; rw [h, zero_mul] at this; exact hne this.symm

/-- The derivative `e^{-W}/(1+W)` on each branch domain. -/
lemma hasDerivAt_lambertW {k : ℤ} {z : ℂ} (hz : z ∈ lambertBranchDomain k) :
    HasDerivAt (lambertW k) (Complex.exp (-lambertW k z) / (1 + lambertW k z)) z := by
  have hd := ((analyticOnNhd_lambertW k z hz).differentiableAt).hasDerivAt
  have hg : HasDerivAt (fun u => lambertW k u * Complex.exp (lambertW k u))
      ((lambertW k z + 1) * Complex.exp (lambertW k z) * deriv (lambertW k) z) z :=
    (((hasDerivAt_id (lambertW k z)).fun_mul (Complex.hasDerivAt_exp (lambertW k z))).congr_deriv
      (by simp only [id_eq, one_mul]; ring)).comp z hd
  have hid : HasDerivAt (fun u => lambertW k u * Complex.exp (lambertW k u)) 1 z := by
    apply (hasDerivAt_id z).congr_of_eventuallyEq
    filter_upwards [(isOpen_lambertBranchDomain k).mem_nhds hz] with u hu
    exact lambertW_mul_exp_lambertW hu
  have hu := hg.unique hid
  have h1 := one_add_lambertW_ne_zero hz
  convert hd using 1
  rw [Complex.exp_neg]
  field_simp
  linear_combination -hu

/-- The principal branch is real throughout its full real domain. -/
theorem lambertW_principal_real {x : ℝ} (hx : -Real.exp (-1) ≤ x) : (lambertW 0 x).im = 0 := by
  rcases hx.lt_or_eq with h | h
  · exact (im_lambertW_zero_ofReal_and_neg_one_lt_re h).1
  · rw [← h, lambertW_zero_neg_exp_neg_one]; simp

/-- The principal real inverse is valid through the branch point. -/
@[dlmf 4.13.E3_1]
theorem lambertW_exp_inverse {x : ℝ} (hx : -1 ≤ x) : lambertW 0 (x * Real.exp x) = x := by
  rcases hx.lt_or_eq with h | h
  · have := lambertW_zero_mul_exp h; rwa [Complex.ofReal_mul] at this
  · subst h
    have : (((-1 : ℝ) : ℂ) * ((Real.exp (-1) : ℝ) : ℂ)) = ((-Real.exp (-1) : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, lambertW_zero_neg_exp_neg_one]; simp

/-- Both indicated lower-branch cut values invert `x exp x` below minus one. -/
@[dlmf 4.13.E3_2]
theorem lambertW_lower_exp_inverse {x : ℝ} (hx : x < -1) :
    lambertW (-1) (x * Real.exp x) = x ∧ lambertWLower 1 (x * Real.exp x) = x := by
  have h : lambertW (-1) (x * Real.exp x) = x := by
    rw [lambertW_eq_lambertBranchValue, ← ofReal_mul]
    exact lambertBranchValue_neg_one_mul_exp hx.le
  refine ⟨h, ?_⟩
  simp only [lambertWLower, Complex.star_def, map_mul, Complex.conj_ofReal]
  rw [h]; simp

/-- Derivative valid on each open analytic branch, including the removable principal origin. -/
@[dlmf 4.13.E4]
theorem hasDerivAt_lambertW_of_mem (k : ℤ) {z : ℂ}
    (hz : if k = 0 then z ∈ lambertPrincipalDomain else z ∈ Complex.slitPlane) :
    HasDerivAt (lambertW k)
      (Complex.exp (-lambertW k z) / (1 + lambertW k z)) z := by
  exact hasDerivAt_lambertW ((ite_mem_iff_mem_lambertBranchDomain k z).mp hz)

/-- The equivalent derivative quotient requires a nonzero argument. -/
@[dlmf 4.13.E4]
theorem deriv_lambertW_eq_div (k : ℤ) {z : ℂ} (hne : z ≠ 0)
    (hz : if k = 0 then z ∈ lambertPrincipalDomain else z ∈ Complex.slitPlane) :
    deriv (lambertW k) z = lambertW k z / (z * (1 + lambertW k z)) := by
  rw [ite_mem_iff_mem_lambertBranchDomain] at hz
  rw [(hasDerivAt_lambertW hz).deriv]
  have h1 := one_add_lambertW_ne_zero hz
  have hW := lambertW_ne_zero hz hne
  have heq := lambertW_mul_exp_lambertW hz
  generalize lambertW k z = w at *
  subst heq
  rw [Complex.exp_neg]
  have := Complex.exp_ne_zero w
  field_simp

open Polynomial in
/-- Vanishing above degree `n` and the leading coefficient `(-1)^n n!`. -/
private lemma lambertDerivPolynomial_coeff (n : ℕ) :
    (∀ m, n < m → (lambertDerivPolynomial n).coeff m = 0) ∧
    (lambertDerivPolynomial n).coeff n = (-1) ^ n * n.factorial := by
  induction n with
  | zero =>
    simp only [lambertDerivPolynomial, coeff_one]
    exact ⟨fun m hm => by simp; omega, by simp⟩
  | succ n ih =>
    obtain ⟨hz, hl⟩ := ih
    set P := lambertDerivPolynomial n
    have hP : lambertDerivPolynomial (n + 1) = derivative P + X * derivative P + P -
        C ((n + 1 : ℂ)) * (X * P) - C (3 * (n + 1 : ℂ)) * P := by
      rw [lambertDerivPolynomial]; simp only [map_mul, map_ofNat]; ring
    have hc : ∀ m, (lambertDerivPolynomial (n + 1)).coeff (m + 1) =
        P.coeff (m + 2) * (m + 2) + P.coeff (m + 1) * (m + 1) + P.coeff (m + 1) -
          (n + 1) * P.coeff m - 3 * (n + 1) * P.coeff (m + 1) := by
      intro m
      rw [hP]
      simp only [coeff_add, coeff_sub, coeff_derivative, coeff_X_mul, coeff_C_mul]
      push_cast; ring
    refine ⟨fun m hm => ?_, ?_⟩
    · obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [hc, hz (m + 2) (by omega), hz (m + 1) (by omega), hz m (by omega)]; ring
    · rw [hc, hz (n + 2) (by omega), hz (n + 1) (by omega), hl]
      push_cast [Nat.factorial_succ]; ring

/-- The nth derivative polynomial has exactly degree n. -/
@[dlmf 4.13.E4_2]
theorem lambertDerivPolynomial_natDegree (n : ℕ) : (lambertDerivPolynomial n).natDegree = n := by
  obtain ⟨hz, hl⟩ := lambertDerivPolynomial_coeff n
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => hz m (by exact_mod_cast hm)
  · rw [hl]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast n.factorial_ne_zero)

/-- The closed form of the `(m+1)`st derivative as a function of `w = W(z)`. -/
@[expose]
def lambertIteratedDerivForm (m : ℕ) (w : ℂ) : ℂ :=
  Complex.exp (-(m + 1 : ℂ) * w) * (lambertDerivPolynomial m).eval w / (1 + w) ^ (2 * m + 1)

/-- The defining equation of `lambertIteratedDerivForm`. -/
theorem lambertIteratedDerivForm_def (m : ℕ) (w : ℂ) :
    lambertIteratedDerivForm m w = Complex.exp (-(m + 1 : ℂ) * w) * (lambertDerivPolynomial m).eval
        w / (1 + w) ^ (2 * m + 1) := rfl

/-- The derivative of the closed form `lambertIteratedDerivForm m`. -/
private lemma hasDerivAt_lambertIteratedDerivForm (m : ℕ) {w : ℂ} (hw : 1 + w ≠ 0) :
    HasDerivAt (lambertIteratedDerivForm m)
      (((Complex.exp (-(m + 1 : ℂ) * w) * (-(m + 1 : ℂ)) * (lambertDerivPolynomial m).eval w +
        Complex.exp (-(m + 1 : ℂ) * w) * (lambertDerivPolynomial m).derivative.eval w) *
          (1 + w) ^ (2 * m + 1) -
        Complex.exp (-(m + 1 : ℂ) * w) * (lambertDerivPolynomial m).eval w *
          ((2 * m + 1 : ℕ) * (1 + w) ^ (2 * m + 1 - 1) * 1)) /
        ((1 + w) ^ (2 * m + 1)) ^ 2) w := by
  have he : HasDerivAt (fun x : ℂ => Complex.exp (-(m + 1 : ℂ) * x))
      (Complex.exp (-(m + 1 : ℂ) * w) * (-(m + 1 : ℂ))) w := by
    simpa using ((hasDerivAt_id w).const_mul (-(m + 1 : ℂ))).cexp
  have hp := (lambertDerivPolynomial m).hasDerivAt w
  have hq : HasDerivAt (fun x : ℂ => (1 + x) ^ (2 * m + 1))
      ((2 * m + 1 : ℕ) * (1 + w) ^ (2 * m + 1 - 1) * 1) w :=
    ((hasDerivAt_id w).const_add 1).pow (2 * m + 1)
  exact (he.mul hp).div hq (pow_ne_zero _ hw)

/-- The `(m+1)`st derivative of a branch on its domain, by induction. -/
private lemma iteratedDeriv_succ_lambertW (k : ℤ) (m : ℕ) :
    ∀ z ∈ lambertBranchDomain k, iteratedDeriv (m + 1) (lambertW k) z = lambertIteratedDerivForm m
        (lambertW k z) := by
  induction m with
  | zero =>
    intro z hz
    rw [iteratedDeriv_one, (hasDerivAt_lambertW hz).deriv, lambertIteratedDerivForm]
    simp [lambertDerivPolynomial]
  | succ m ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv (m + 1) (lambertW k) =ᶠ[𝓝 z] fun u => lambertIteratedDerivForm m
        (lambertW k u) := by
      filter_upwards [(isOpen_lambertBranchDomain k).mem_nhds hz] with u hu
      exact ih u hu
    rw [hev.deriv_eq]
    have h1 := one_add_lambertW_ne_zero hz
    have hc : HasDerivAt (fun u => lambertIteratedDerivForm m (lambertW k u)) _ z :=
      (hasDerivAt_lambertIteratedDerivForm m h1).comp z (hasDerivAt_lambertW hz)
    rw [hc.deriv]
    clear hc hev ih
    generalize lambertW k z = w at *
    rw [lambertIteratedDerivForm, lambertDerivPolynomial]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat]
    have e1 : Complex.exp (-(↑(m + 1) + 1 : ℂ) * w) =
        Complex.exp (-(m + 1 : ℂ) * w) * Complex.exp (-w) := by
      rw [← Complex.exp_add]; push_cast; ring_nf
    rw [e1]
    have hpow : (1 + w) ^ (2 * (m + 1) + 1) = (1 + w) ^ (2 * m + 1) * (1 + w) ^ 2 := by
      ring
    have hpow2 : (1 + w) ^ (2 * m + 1 - 1) * (1 + w) = (1 + w) ^ (2 * m + 1) := by
      rw [← pow_succ]; congr 1
    rw [hpow, ← hpow2]
    field_simp
    push_cast
    ring

/-- Every positive derivative order on every analytic branch. -/
@[dlmf 4.13.E4_1]
theorem lambertW_iteratedDeriv (k n : ℤ) (hn : 1 ≤ n) {z : ℂ}
    (hz : if k = 0 then z ∈ lambertPrincipalDomain else z ∈ Complex.slitPlane) :
    iteratedDeriv n.toNat (lambertW k) z =
      Complex.exp (-n * lambertW k z) *
        (lambertDerivPolynomial (n.toNat - 1)).eval (lambertW k z) /
      (1 + lambertW k z) ^ (2 * n.toNat - 1) := by
  rw [ite_mem_iff_mem_lambertBranchDomain] at hz
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
  have hm : ((m : ℤ) + 1).toNat = m + 1 := by omega
  rw [hm, iteratedDeriv_succ_lambertW k m z hz, lambertIteratedDerivForm]
  simp only [Nat.add_sub_cancel, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  push_cast; ring_nf

end DLMF.Elementary
end
end
