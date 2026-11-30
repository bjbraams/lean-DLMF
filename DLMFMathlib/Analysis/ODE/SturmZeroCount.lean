/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.SturmLiouville
import DLMFMathlib.Analysis.ODE.SturmDeformation
import DLMFMathlib.Analysis.ODE.SturmComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Sturm comparison and zero counts of the basic solution

For `u'' = (Q - μ₁) u` and `v'' = (Q - μ₂) v` with `μ₁ < μ₂`, the Wronskian
`W = u' v - u v'` satisfies `W' = (μ₂ - μ₁) u v`. If `u` has no zero in `(a, b)` and each end
of `[a, b]` is either a zero of `u` or a point where `W` vanishes, then `v` vanishes in
`(a, b)`. Counting over consecutive zeros, if `u`, `v` have proportional data at `0`, then `v`
has at least as many zeros in `(0, X)` as `u` has in `(0, X]`, and one more when
`u'(X) = v'(X) = 0`.

## Main definitions

* `basicSolutionZeroCount`: the number of zeros of the basic solution in `(0, X]`.

## Main results

* `eventually_basicSolutionZeroCount_eq`: local constancy of the zero count in the parameter
  while `X` is not a zero.
* `basicSolutionZeroCount_mono`: the zero count is monotone in `X`.
* `basicSolutionZeroCount_add_le_ncard_Ioo_of_lt`: monotonicity of the zero count in the
  parameter (Sturm comparison).
-/

@[expose] public section

open Set Filter Topology

namespace ODE

/-- A continuous function positive on `(a, b)` is nonnegative at `a`. -/
private lemma nonneg_left_of_pos_Ioo {f : ℝ → ℝ} {a b : ℝ} (hf : Continuous f) (hab : a < b)
    (h : ∀ x ∈ Ioo a b, 0 < f x) : 0 ≤ f a :=
  ge_of_tendsto (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT hab) fun x hx => (h x hx).le)

/-- A continuous function positive on `(a, b)` is nonnegative at `b`. -/
private lemma nonneg_right_of_pos_Ioo {f : ℝ → ℝ} {a b : ℝ} (hf : Continuous f) (hab : a < b)
    (h : ∀ x ∈ Ioo a b, 0 < f x) : 0 ≤ f b :=
  ge_of_tendsto (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT hab) fun x hx => (h x hx).le)

variable {Q u u' v v' : ℝ → ℝ} {μ₁ μ₂ a b : ℝ}

/-- **Core of the comparison.** With `μ₁ < μ₂`, `u, v > 0` on `(a, b)`, and at each end
either `u = 0` or `W = u' v - u v' = 0`, we get a contradiction: `W` increases strictly. -/
private lemma sturm_comparison_false (hμ : μ₁ < μ₂) (hab : a < b) (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu' : ∀ x, HasDerivAt u' ((Q x - μ₁) * u x) x) (hv : ∀ x, HasDerivAt v (v' x) x)
    (hv' : ∀ x, HasDerivAt v' ((Q x - μ₂) * v x) x) (hup : ∀ x ∈ Ioo a b, 0 < u x)
    (hvp : ∀ x ∈ Ioo a b, 0 < v x) (ha : u a = 0 ∨ u' a * v a - u a * v' a = 0)
    (hb : u b = 0 ∨ u' b * v b - u b * v' b = 0) : False := by
  set W : ℝ → ℝ := fun x => u' x * v x - u x * v' x
  have hW : ∀ x, HasDerivAt W ((μ₂ - μ₁) * (u x * v x)) x := fun x =>
    (((hu' x).mul (hv x)).sub ((hu x).mul (hv' x))).congr_deriv (by ring)
  have hmono : StrictMonoOn W (Icc a b) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b)
      (fun x _ => (hW x).continuousAt.continuousWithinAt) (fun x _ => (hW x).hasDerivWithinAt)
      fun x hx => by
        rw [interior_Icc] at hx
        have := hup x hx; have := hvp x hx
        have : 0 < μ₂ - μ₁ := by linarith
        positivity
  have hlt : W a < W b := hmono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have hWa : 0 ≤ W a := by
    rcases ha with h | h
    · have h1 := nonneg_of_hasDerivAt_of_eq_zero_left hab (hu a) h fun x hx => (hup x hx).le
      have h2 := nonneg_left_of_pos_Ioo hvc hab hvp
      simp only [W, h, zero_mul, sub_zero]; positivity
    · exact h.symm.le
  have hWb : W b ≤ 0 := by
    rcases hb with h | h
    · have h1 := nonpos_of_hasDerivAt_of_eq_zero_right hab (hu b) h fun x hx => (hup x hx).le
      have h2 := nonneg_right_of_pos_Ioo hvc hab hvp
      simp only [W, h, zero_mul, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg h1 h2
    · exact h.le
  linarith

/-- **Comparison in the parameter.** Let `μ₁ < μ₂`, `u'' = (Q - μ₁) u`, `v'' = (Q - μ₂) v`,
`u ≠ 0` on `(a, b)`, and at each end either `u = 0` or `u' v - u v' = 0`. Then `v` vanishes
somewhere in `(a, b)`. -/
private lemma sturm_comparison_exists_zero (hμ : μ₁ < μ₂) (hab : a < b)
    (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu' : ∀ x, HasDerivAt u' ((Q x - μ₁) * u x) x) (hv : ∀ x, HasDerivAt v (v' x) x)
    (hv' : ∀ x, HasDerivAt v' ((Q x - μ₂) * v x) x) (hu0 : ∀ x ∈ Ioo a b, u x ≠ 0)
    (ha : u a = 0 ∨ u' a * v a - u a * v' a = 0)
    (hb : u b = 0 ∨ u' b * v b - u b * v' b = 0) : ∃ x ∈ Ioo a b, v x = 0 := by
  by_contra hcon
  push Not at hcon
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have sign : ∀ {f : ℝ → ℝ}, Continuous f → (∀ x ∈ Ioo a b, f x ≠ 0) →
      ∃ σ : ℝ, σ ≠ 0 ∧ ∀ x ∈ Ioo a b, 0 < σ * f x := by
    intro f hf h0
    rcases pos_or_neg_of_ne_zero hf.continuousOn h0 with h | h
    · exact ⟨1, one_ne_zero, fun x hx => by simpa using h x hx⟩
    · exact ⟨-1, by norm_num, fun x hx => by have := h x hx; linarith⟩
  obtain ⟨σ, hσ, hσu⟩ := sign huc hu0
  obtain ⟨τ, hτ, hτv⟩ := sign hvc hcon
  refine sturm_comparison_false (Q := Q) (u := fun x => σ * u x) (u' := fun x => σ * u' x)
    (v := fun x => τ * v x) (v' := fun x => τ * v' x) hμ hab (fun x => (hu x).const_mul σ)
    (fun x => ((hu' x).const_mul σ).congr_deriv (by ring)) (fun x => (hv x).const_mul τ)
    (fun x => ((hv' x).const_mul τ).congr_deriv (by ring)) hσu hτv ?_ ?_
  · rcases ha with h | h
    · left; simp [h]
    · right; linear_combination σ * τ * h
  · rcases hb with h | h
    · left; simp [h]
    · right; linear_combination σ * τ * h

/-- **Counting comparison.** Let `μ₁ < μ₂`, `u'' = (Q - μ₁) u`, `v'' = (Q - μ₂) v` with
`u' v - u v' = 0` at `0`, and `X > 0`. If `u` has finitely many zeros in `(0, X]`, then `v`
has at least as many zeros in `(0, X)` (one in each gap between consecutive zeros of `u`,
starting from `0`). -/
private lemma sturm_comparison_ncard_zeros_le (hμ : μ₁ < μ₂) {X : ℝ} (hX : 0 < X)
    (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu' : ∀ x, HasDerivAt u' ((Q x - μ₁) * u x) x) (hv : ∀ x, HasDerivAt v (v' x) x)
    (hv' : ∀ x, HasDerivAt v' ((Q x - μ₂) * v x) x) (hW0 : u' 0 * v 0 - u 0 * v' 0 = 0)
    (hfin : {x | x ∈ Ioc 0 X ∧ u x = 0}.Finite) (hfin' : {x | x ∈ Ioo 0 X ∧ v x = 0}.Finite) :
    {x | x ∈ Ioc 0 X ∧ u x = 0}.ncard + (if u' X = 0 ∧ v' X = 0 ∧ u X ≠ 0 then 1 else 0) ≤
      {x | x ∈ Ioo 0 X ∧ v x = 0}.ncard := by
  classical
  set Z := {x | x ∈ Ioc 0 X ∧ u x = 0} with hZ
  set F := hfin.toFinset
  have hF : ∀ x, x ∈ F ↔ x ∈ Z := fun x => hfin.mem_toFinset
  -- the previous zero (or `0`)
  set prev : ℝ → ℝ := fun z => (insert 0 (F.filter (· < z))).max' (Finset.insert_nonempty _ _)
  have hprev0 : ∀ z, 0 ≤ prev z := fun z => Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hprevlt : ∀ z ∈ Z, prev z < z := by
    intro z hz
    refine (Finset.max'_lt_iff _ _).mpr fun y hy => ?_
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hz.1.1
    · exact (Finset.mem_filter.mp hy).2
  have hprevmem : ∀ z, prev z = 0 ∨ prev z ∈ Z := by
    intro z
    rcases Finset.mem_insert.mp (Finset.max'_mem (insert 0 (F.filter (· < z)))
      (Finset.insert_nonempty _ _)) with h | h
    · exact Or.inl h
    · exact Or.inr ((hF _).mp (Finset.mem_filter.mp h).1)
  have hle_prev : ∀ z y, y ∈ Z → y < z → y ≤ prev z := fun z y hy hyz =>
    Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(hF y).mpr hy, hyz⟩))
  have hgap : ∀ z ∈ Z, ∃ x ∈ Ioo (prev z) z, v x = 0 := by
    intro z hz
    refine sturm_comparison_exists_zero hμ (hprevlt z hz) hu hu' hv hv' (fun x hx h0 => ?_) ?_
      (Or.inl hz.2)
    · have hxZ : x ∈ Z := ⟨⟨(hprev0 z).trans_lt hx.1, hx.2.le.trans hz.1.2⟩, h0⟩
      exact absurd (hle_prev z x hxZ hx.2) (not_le.mpr hx.1)
    · rcases hprevmem z with h | h
      · right; rw [h]; exact hW0
      · left; exact h.2
  choose! φ hφ hφ0 using hgap
  have hφmem : ∀ z ∈ Z, φ z ∈ {x | x ∈ Ioo 0 X ∧ v x = 0} := fun z hz =>
    ⟨⟨(hprev0 z).trans_lt (hφ z hz).1, (hφ z hz).2.trans_le hz.1.2⟩, hφ0 z hz⟩
  have hφlt : ∀ z ∈ Z, ∀ z' ∈ Z, z < z' → φ z < φ z' := fun z hz z' hz' h =>
    ((hφ z hz).2.trans_le (hle_prev z' z hz h)).trans (hφ z' hz').1
  have hinj : InjOn φ Z := by
    intro z hz z' hz' he
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hφlt z hz z' hz' h).ne he
    · exact (hφlt z' hz' z hz h).ne he.symm
  split_ifs with hN
  · -- one more zero in the last gap, where `W(X) = 0`
    set m := (insert 0 F).max' (Finset.insert_nonempty _ _)
    have hm0 : 0 ≤ m := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
    have hZm : ∀ z ∈ Z, z ≤ m := fun z hz =>
      Finset.le_max' _ _ (Finset.mem_insert_of_mem ((hF z).mpr hz))
    have hmmem : m = 0 ∨ m ∈ Z := by
      rcases Finset.mem_insert.mp (Finset.max'_mem (insert 0 F) (Finset.insert_nonempty _ _))
        with h | h
      · exact Or.inl h
      · exact Or.inr ((hF _).mp h)
    have hmX : m < X := by
      rcases hmmem with h | h
      · rw [h]; exact hX
      · exact lt_of_le_of_ne h.1.2 fun he => hN.2.2 (he ▸ h.2)
    obtain ⟨ψ, hψ, hψ0⟩ := sturm_comparison_exists_zero hμ hmX hu hu' hv hv'
      (fun x hx h0 => absurd (hZm x ⟨⟨hm0.trans_lt hx.1, hx.2.le⟩, h0⟩) (not_le.mpr hx.1))
      (by rcases hmmem with h | h
          · right; rw [h]; exact hW0
          · left; exact h.2)
      (Or.inr (by rw [hN.1, hN.2.1]; ring))
    have hXZ : X ∉ Z := fun h => hN.2.2 h.2
    set φ' : ℝ → ℝ := fun z => if z = X then ψ else φ z
    have key := Set.ncard_le_ncard_of_injOn φ' (s := insert X Z)
      (t := {x | x ∈ Ioo 0 X ∧ v x = 0}) ?_ ?_ hfin'
    · rwa [Set.ncard_insert_of_notMem hXZ hfin] at key
    · intro z hz
      rcases mem_insert_iff.mp hz with rfl | hz
      · simp only [φ', ↓reduceIte]
        exact ⟨⟨hm0.trans_lt hψ.1, hψ.2⟩, hψ0⟩
      · have hzX : z ≠ X := fun h => hXZ (h ▸ hz)
        simp only [φ', hzX, ↓reduceIte]
        exact hφmem z hz
    · have hφm : ∀ z ∈ Z, φ z < ψ := fun z hz => ((hφ z hz).2.trans_le (hZm z hz)).trans hψ.1
      intro z hz z' hz' he
      rcases mem_insert_iff.mp hz with rfl | hz <;> rcases mem_insert_iff.mp hz' with rfl | hz'
      · rfl
      · have hzX : z' ≠ z := fun h => hXZ (h ▸ hz')
        simp only [φ', hzX, ↓reduceIte] at he
        exact absurd he.symm (hφm z' hz').ne
      · have hzX : z ≠ z' := fun h => hXZ (h ▸ hz)
        simp only [φ', hzX, ↓reduceIte] at he
        exact absurd he (hφm z hz).ne
      · have h1 : z ≠ X := fun h => hXZ (h ▸ hz)
        have h2 : z' ≠ X := fun h => hXZ (h ▸ hz')
        simp only [φ', h1, h2, ↓reduceIte] at he
        exact hinj hz hz' he
  · simpa using Set.ncard_le_ncard_of_injOn φ hφmem hinj hfin'

/-! ### The oscillation theorem for separated boundary conditions -/

section Osc

variable {V : ℝ → ℝ} {B L : ℝ} {odd0 : Bool}

/-- The number of zeros of the basic solution `basicSolution V odd0 h` in `(0, X]`. -/
noncomputable def basicSolutionZeroCount (V : ℝ → ℝ) (odd0 : Bool) (h X : ℝ) : ℕ :=
  {x | x ∈ Ioc 0 X ∧ basicSolution V odd0 h x = 0}.ncard

/-- At `x`, the function `(basicSolution V odd0 h)` has derivative
`(deriv (basicSolution V odd0 h) x)`. -/
lemma hasDerivAt_basicSolution (hV : Continuous V) (h x : ℝ) :
    HasDerivAt (basicSolution V odd0 h) (deriv (basicSolution V odd0 h) x) x :=
  (basicSolution_initial_and_isSol hV odd0 h).2.2.hasDerivAt x

/-- At `x`, the function `(deriv (basicSolution V odd0 h))` has derivative
`((V x - h) * basicSolution V odd0 h x)`. -/
private lemma hasDerivAt_deriv_basicSolution (hV : Continuous V) (h x : ℝ) :
    HasDerivAt (deriv (basicSolution V odd0 h)) ((V x - h) * basicSolution V odd0 h x) x :=
  (basicSolution_initial_and_isSol hV odd0 h).2.2.2 x

/-- At a zero of a basic solution its derivative does not vanish. -/
lemma deriv_basicSolution_ne_zero_of_basicSolution_eq_zero (hV : Continuous V) {h x : ℝ}
    (h0 : basicSolution V odd0 h x = 0) :
    deriv (basicSolution V odd0 h) x ≠ 0 := fun h1 =>
  basicSolution_ne_zero hV odd0 h
      (isSturmLiouvilleSolution_eq_zero_of_eq_zero_of_deriv_eq_zero hV
      (basicSolution_initial_and_isSol hV odd0 h).2.2 h0 h1)

/-- A basic solution has finitely many zeros in a bounded interval `(a, b]`. -/
lemma basicSolution_zeros_Ioc_finite (hV : Continuous V) (h a b : ℝ) :
    {x | x ∈ Ioc a b ∧ basicSolution V odd0 h x = 0}.Finite :=
  (isSturmLiouvilleSolution_zeros_Icc_finite hV (basicSolution_initial_and_isSol hV odd0 h).2.2
      (basicSolution_ne_zero hV odd0 h) a b).subset
    fun _ hx => ⟨Ioc_subset_Icc_self hx.1, hx.2⟩

/-- A basic solution has finitely many zeros in a bounded interval `(a, b)`. -/
lemma basicSolution_zeros_Ioo_finite (hV : Continuous V) (h a b : ℝ) :
    {x | x ∈ Ioo a b ∧ basicSolution V odd0 h x = 0}.Finite :=
  (basicSolution_zeros_Ioc_finite hV h a b).subset fun _ hx => ⟨Ioo_subset_Ioc_self hx.1, hx.2⟩

/-- Two basic solutions with the same boundary type at `0` have zero Wronskian at `0`. -/
private lemma basicSolution_wronskian_zero_eq_zero (hV : Continuous V) (h h' : ℝ) :
    deriv (basicSolution V odd0 h) 0 * basicSolution V odd0 h' 0 - basicSolution V odd0 h 0 *
        deriv (basicSolution V odd0 h') 0
      = 0 := by
  rw [(basicSolution_initial_and_isSol hV odd0 h).1,
      (basicSolution_initial_and_isSol hV odd0 h).2.1,
      (basicSolution_initial_and_isSol hV odd0 h').1,
    (basicSolution_initial_and_isSol hV odd0 h').2.1]; ring

/-- Uniformly near `h₀`, the basic solution is positive on `(0, δ]`. -/
lemma eventually_basicSolution_pos_Ioc (hV : Continuous V) (hB : ∀ x, |V x| ≤ B) (h₀ : ℝ) :
    ∃ δ > 0, ∀ᶠ h in 𝓝 h₀, ∀ x ∈ Ioc 0 δ, 0 < basicSolution V odd0 h x := by
  obtain ⟨c1, c2⟩ := continuous_uncurry_basicSolution hV hB odd0
  cases odd0
  · have h1 : (0 : ℝ) < Function.uncurry (basicSolution V false) (h₀, 0) := by
      simp [(basicSolution_initial_and_isSol hV false h₀).1, basicInitValue]
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      (c1.continuousAt.eventually (lt_mem_nhds h1))
    refine ⟨ε / 2, by positivity, ?_⟩
    filter_upwards [Metric.ball_mem_nhds h₀ hε] with h hh x hx
    have := @hball (h, x) (by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨hh, ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; linarith [hx.2])
    simpa using this
  · have h1 : (0 : ℝ) < Function.uncurry (fun h x => deriv (basicSolution V true h) x) (h₀, 0) := by
      simp [(basicSolution_initial_and_isSol hV true h₀).2.1, basicInitSlope]
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      (c2.continuousAt.eventually (lt_mem_nhds h1))
    refine ⟨ε / 2, by positivity, ?_⟩
    filter_upwards [Metric.ball_mem_nhds h₀ hε] with h hh x hx
    have hpos : ∀ t ∈ interior (Icc 0 x), 0 < deriv (basicSolution V true h) t := fun t ht => by
      rw [interior_Icc] at ht
      have := @hball (h, t) (by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨hh, ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; linarith [hx.2, ht.2])
      simpa using this
    have hm := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 x)
      (fun t _ => (hasDerivAt_basicSolution hV h t).continuousAt.continuousWithinAt)
      (fun t _ => (hasDerivAt_basicSolution hV h t).hasDerivWithinAt) hpos
    have := hm (left_mem_Icc.2 hx.1.le) (right_mem_Icc.2 hx.1.le) hx.1
    simpa [(basicSolution_initial_and_isSol hV true h).1, basicInitValue] using this

/-- Below the potential, `y y'` is positive on `(0, ∞)`. -/
lemma basicSolution_mul_deriv_pos_of_lt_neg (hV : Continuous V) (hB : ∀ x, |V x| ≤ B)
    {h : ℝ} (hh : h < -B) {x : ℝ}
    (hx : 0 < x) : 0 < basicSolution V odd0 h x * deriv (basicSolution V odd0 h) x := by
  set y := basicSolution V odd0 h
  have hE : ∀ t, HasDerivAt (fun t => y t * deriv y t)
      (deriv y t ^ 2 + (V t - h) * y t ^ 2) t := fun t =>
    ((hasDerivAt_basicSolution hV h t).mul
        (hasDerivAt_deriv_basicSolution hV h t)).congr_deriv (by ring)
  have hpos : ∀ t, 0 < deriv y t ^ 2 + (V t - h) * y t ^ 2 := fun t => by
    have hVt : 0 < V t - h := by linarith [neg_abs_le (V t), hB t]
    by_cases h0 : y t = 0
    · have := deriv_basicSolution_ne_zero_of_basicSolution_eq_zero hV h0
      have := pow_pos (abs_pos.2 this) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg (y t)]
    · have := pow_pos (abs_pos.2 h0) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg (deriv y t), mul_pos hVt this]
  have hm := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 x)
    (fun t _ => (hE t).continuousAt.continuousWithinAt) (fun t _ => (hE t).hasDerivWithinAt)
    (fun t _ => hpos t)
  have := hm (left_mem_Icc.2 hx.le) (right_mem_Icc.2 hx.le) hx
  have h00 : y 0 * deriv y 0 = 0 := by
    simp only [y]; rw [(basicSolution_initial_and_isSol hV odd0 h).1,
        (basicSolution_initial_and_isSol hV odd0 h).2.1]
    cases odd0 <;> simp [basicInitValue, basicInitSlope]
  linarith

/-- **Local constancy of the zero count** in `(0, X]` while `X` is not a zero. -/
lemma eventually_basicSolutionZeroCount_eq (hV : Continuous V) (hB : ∀ x, |V x| ≤ B)
    {h₀ X : ℝ} (hX : 0 < X)
    (hY : basicSolution V odd0 h₀ X ≠ 0) : ∀ᶠ h in 𝓝 h₀, basicSolutionZeroCount V odd0 h X =
        basicSolutionZeroCount V odd0 h₀ X := by
  obtain ⟨δ, hδ, hev⟩ := eventually_basicSolution_pos_Ioc (odd0 := odd0) hV hB h₀
  set δ' := min δ (X / 2)
  have hδ' : 0 < δ' := by positivity
  have hδ'X : δ' < X := (min_le_right _ _).trans_lt (by linarith)
  have hev' : ∀ᶠ h in 𝓝 h₀, ∀ x ∈ Ioc 0 δ', 0 < basicSolution V odd0 h x :=
    hev.mono fun h hh x hx => hh x ⟨hx.1, hx.2.trans (min_le_left _ _)⟩
  have key : ∀ h, (∀ x ∈ Ioc 0 δ', 0 < basicSolution V odd0 h x) →
      {x | x ∈ Ioc 0 X ∧ basicSolution V odd0 h x = 0} =
          {x | x ∈ Icc δ' X ∧ basicSolution V odd0 h x = 0} := by
    intro h hh
    ext x
    simp only [mem_ofPred_eq, mem_Ioc, mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨?_, h2⟩, h3⟩
      by_contra hlt
      have := hh x ⟨h1, (not_le.1 hlt).le⟩
      linarith
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨hδ'.trans_le h1, h2⟩, h3⟩
  obtain ⟨c1, c2⟩ := continuous_uncurry_basicSolution hV hB odd0
  have hst := SturmDeformation.eventually_ncard_eq (T := ℝ) (Y := basicSolution V odd0)
    (Y' := fun h x => deriv (basicSolution V odd0 h) x) (Λ := univ) (U := univ)
        isOpen_univ isOpen_univ
    (a := δ') (b := X) (subset_univ _) c1.continuousOn c2.continuousOn
    (fun t _ x _ => hasDerivAt_basicSolution hV t x)
        (fun t _ x _ h0 => deriv_basicSolution_ne_zero_of_basicSolution_eq_zero hV h0)
    (mem_univ h₀) (hev'.self_of_nhds δ' ⟨hδ', le_rfl⟩).ne' hY
  filter_upwards [hev', hst] with h hh hs
  simp only [basicSolutionZeroCount]
  rw [key h hh, key h₀ hev'.self_of_nhds, hs]

/-- A set meeting every `(-∞, c)` in a finite set is discrete. -/
lemma exists_isolated_of_inter_Iio_finite {S : Set ℝ}
    (hfin : ∀ c, (S ∩ Iio c).Finite) (h₀ : ℝ) :
    ∃ ε > 0, ∀ h ∈ S, |h - h₀| < ε → h = h₀ := by
  set T : Set ℝ := (S ∩ Iio (h₀ + 1)) \ {h₀}
  have hT : IsOpen Tᶜ := ((hfin _).sdiff).isClosed.isOpen_compl
  have hmem : h₀ ∈ Tᶜ := fun h => h.2 rfl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hT h₀ hmem
  refine ⟨min ε 1, by positivity, fun h hS hh => ?_⟩
  by_contra hne
  have hlt : h < h₀ + 1 := by linarith [(abs_lt.1 hh).2, min_le_right ε 1]
  exact hball (show dist h h₀ < ε by
    rw [Real.dist_eq]; exact hh.trans_le (min_le_left _ _)) ⟨⟨hS, hlt⟩, hne⟩

/-- If `h₀` is isolated in `S` with radius `ε` and `h₀ - ε < h < h₀`, then the points of `S`
up to `h` are those below `h₀`. -/
lemma inter_Iic_eq_inter_Iio_of_isolated_left {S : Set ℝ} {ε h₀ h : ℝ}
    (hiso : ∀ t ∈ S, |t - h₀| < ε → t = h₀)
    (hh : h ∈ Ioo (h₀ - ε) h₀) : S ∩ Iic h = S ∩ Iio h₀ := by
  ext t
  simp only [mem_inter_iff, mem_Iic, mem_Iio]
  constructor
  · rintro ⟨hS, ht⟩; exact ⟨hS, ht.trans_lt hh.2⟩
  · rintro ⟨hS, ht⟩
    refine ⟨hS, ?_⟩
    by_contra hlt
    have := hiso t hS (abs_lt.2 ⟨by linarith [hh.1], by linarith [hh.1, hh.2]⟩)
    linarith

/-- If `h₀` is isolated in `S` with radius `ε` and `h₀ ≤ h < h₀ + ε`, then the points of `S`
up to `h` are those up to `h₀`. -/
lemma inter_Iic_eq_inter_Iic_of_isolated_right {S : Set ℝ} {ε h₀ h : ℝ}
    (hiso : ∀ t ∈ S, |t - h₀| < ε → t = h₀)
    (hh : h ∈ Ico h₀ (h₀ + ε)) : S ∩ Iic h = S ∩ Iic h₀ := by
  ext t
  simp only [mem_inter_iff, mem_Iic]
  constructor
  · rintro ⟨hS, ht⟩
    refine ⟨hS, ?_⟩
    by_contra hlt
    have := hiso t hS (abs_lt.2 ⟨by linarith [hh.1, hh.2], by linarith [hh.2]⟩)
    linarith
  · rintro ⟨hS, ht⟩; exact ⟨hS, ht.trans hh.1⟩

/-- For `h₀ ∈ S`, the points of `S` up to `h₀` are `h₀` together with those below it. -/
private lemma inter_Iic_eq_insert_inter_Iio {S : Set ℝ} {h₀ : ℝ} (hS : h₀ ∈ S) :
    S ∩ Iic h₀ = insert h₀ (S ∩ Iio h₀) := by
  ext t
  simp only [mem_inter_iff, mem_Iic, mem_Iio, mem_insert_iff]
  constructor
  · rintro ⟨h1, h2⟩
    rcases h2.lt_or_eq with h | h
    · exact Or.inr ⟨h1, h⟩
    · exact Or.inl h
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨hS, le_rfl⟩
    · exact ⟨h1, h2.le⟩

/-- For `h₀ ∈ S` with `S` locally finite from below, counting up to `h₀` counts one more point
than counting below `h₀`. -/
lemma ncard_inter_Iic_eq_ncard_inter_Iio_add_one {S : Set ℝ}
    (hfin : ∀ c, (S ∩ Iio c).Finite) {h₀ : ℝ} (hS : h₀ ∈ S) :
    (S ∩ Iic h₀).ncard = (S ∩ Iio h₀).ncard + 1 := by
  rw [inter_Iic_eq_insert_inter_Iio hS, Set.ncard_insert_of_notMem (by simp) (hfin _)]

/-- **The zero count near a zero at the end.** If `y(e, X) = 0`, then for some small `δ` and all
`h` near `e`, the zeros in `(0, X]` are those in `(0, X - δ]` plus exactly one more when
`y'(e, X) y(h, X) ≥ 0`, and no more when `y'(e, X) y(h, X) < 0`. -/
lemma eventually_basicSolutionZeroCount_eq_near_zero_endpoint (hV : Continuous V)
    (hB : ∀ x, |V x| ≤ B) {e X : ℝ} (hX : 0 < X)
    (he : basicSolution V odd0 e X = 0) :
    ∃ δ, 0 < δ ∧ δ < X ∧ basicSolution V odd0 e (X - δ) ≠ 0 ∧ ∀ᶠ h in 𝓝 e,
      (0 ≤ deriv (basicSolution V odd0 e) X * basicSolution V odd0 h X →
        basicSolutionZeroCount V odd0 h X = basicSolutionZeroCount V odd0 h (X - δ) + 1) ∧
      (deriv (basicSolution V odd0 e) X * basicSolution V odd0 h X < 0 →
        basicSolutionZeroCount V odd0 h X = basicSolutionZeroCount V odd0 h (X - δ)) := by
  set s := deriv (basicSolution V odd0 e) X
  have hs : s ≠ 0 := deriv_basicSolution_ne_zero_of_basicSolution_eq_zero hV he
  obtain ⟨c1, c2⟩ := continuous_uncurry_basicSolution hV hB odd0
  have h1 : (0 : ℝ) < (fun p : ℝ × ℝ => s * deriv (basicSolution V odd0 p.1) p.2) (e, X) := by
    exact mul_self_pos.2 hs
  have hc : Continuous fun p : ℝ × ℝ => s * deriv (basicSolution V odd0 p.1) p.2 :=
    continuous_const.mul c2
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (hc.continuousAt.eventually (lt_mem_nhds h1))
  set δ := min (ε / 2) (X / 2)
  have hδ : 0 < δ := by positivity
  have hδX : δ < X := (min_le_right _ _).trans_lt (by linarith)
  have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  -- strict monotonicity of `s y(h, ·)` on `[X - δ, X]`
  have hmono : ∀ h, dist h e < ε →
      StrictMonoOn (fun x => s * basicSolution V odd0 h x) (Icc (X - δ) X) :=
    fun h hh => strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (fun t _ => ((hasDerivAt_basicSolution hV h t).const_mul s).continuousAt.continuousWithinAt)
      (fun t _ => ((hasDerivAt_basicSolution hV h t).const_mul s).hasDerivWithinAt) fun t ht => by
        rw [interior_Icc] at ht
        have := @hball (h, t) (by
          rw [Prod.dist_eq, max_lt_iff]
          refine ⟨hh, ?_⟩
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
        simpa using this
  have hXδ : X - δ ∈ Icc (X - δ) X := left_mem_Icc.2 (by linarith)
  have hXX : X ∈ Icc (X - δ) X := right_mem_Icc.2 (by linarith)
  have hneg : s * basicSolution V odd0 e (X - δ) < 0 := by
    have := hmono e (dist_self e ▸ hε) hXδ hXX (by linarith)
    simpa [he] using this
  refine ⟨δ, hδ, hδX, fun h0 => by simp [h0] at hneg, ?_⟩
  have hcont : Continuous fun h => s * basicSolution V odd0 h (X - δ) :=
    continuous_const.mul (continuous_basicSolution_param hV odd0 _).1
  filter_upwards [Metric.ball_mem_nhds e hε, hcont.continuousAt.eventually (gt_mem_nhds hneg)]
    with h hh hneg'
  have hm := hmono h hh
  have hfin := basicSolution_zeros_Ioc_finite (odd0 := odd0) hV h 0 (X - δ)
  constructor
  · intro hpos
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc (by linarith) (fun t ht =>
      ((hasDerivAt_basicSolution hV h t).const_mul s).continuousAt.continuousWithinAt)
      (show (0 : ℝ) ∈ Icc (s * basicSolution V odd0 h (X - δ)) (s * basicSolution V odd0 h X) from
        ⟨hneg'.le, hpos⟩)
    have hz1 : X - δ < z := by
      rcases hz.1.lt_or_eq with h' | h'
      · exact h'
      · simp only at hz0; rw [← h'] at hz0; linarith
    have hYz : basicSolution V odd0 h z = 0 := by
      simp only at hz0; rcases mul_eq_zero.1 hz0 with h' | h'
      · exact absurd h' hs
      · exact h'
    have heq : {x | x ∈ Ioc 0 X ∧ basicSolution V odd0 h x = 0} =
        insert z {x | x ∈ Ioc 0 (X - δ) ∧ basicSolution V odd0 h x = 0} := by
      ext x
      simp only [mem_ofPred_eq, mem_insert_iff, mem_Ioc]
      constructor
      · rintro ⟨⟨hx1, hx2⟩, hx3⟩
        by_cases hxl : x ≤ X - δ
        · exact Or.inr ⟨⟨hx1, hxl⟩, hx3⟩
        · left
          refine hm.injOn ⟨(not_le.1 hxl).le, hx2⟩ hz ?_
          simp only [hx3, hYz]
      · rintro (rfl | ⟨⟨hx1, hx2⟩, hx3⟩)
        · exact ⟨⟨by linarith, hz.2⟩, hYz⟩
        · exact ⟨⟨hx1, by linarith⟩, hx3⟩
    simp only [basicSolutionZeroCount]
    rw [heq, Set.ncard_insert_of_notMem (fun h' => by linarith [h'.1.2]) hfin]
  · intro hneg2
    have heq : {x | x ∈ Ioc 0 X ∧ basicSolution V odd0 h x = 0} =
        {x | x ∈ Ioc 0 (X - δ) ∧ basicSolution V odd0 h x = 0} := by
      ext x
      simp only [mem_ofPred_eq, mem_Ioc]
      constructor
      · rintro ⟨⟨hx1, hx2⟩, hx3⟩
        refine ⟨⟨hx1, ?_⟩, hx3⟩
        by_contra hxl
        have hxI : x ∈ Icc (X - δ) X := ⟨(not_le.1 hxl).le, hx2⟩
        have := hm.monotoneOn hxI hXX hx2
        simp only [hx3, mul_zero] at this
        linarith
      · rintro ⟨⟨hx1, hx2⟩, hx3⟩
        exact ⟨⟨hx1, by linarith⟩, hx3⟩
    simp only [basicSolutionZeroCount]
    rw [heq]

/-- The zero count of a basic solution is monotone in the right endpoint. -/
lemma basicSolutionZeroCount_mono (hV : Continuous V) (h : ℝ) {X X' : ℝ} (hXX : X ≤ X') :
    basicSolutionZeroCount V odd0 h X ≤ basicSolutionZeroCount V odd0 h X' :=
  Set.ncard_le_ncard (fun _ hx => ⟨⟨hx.1.1, hx.1.2.trans hXX⟩, hx.2⟩)
      (basicSolution_zeros_Ioc_finite hV h 0 X')

/-- The zeros in `(0, X]` versus `(0, X)` when `X` is a zero. -/
lemma basicSolutionZeroCount_eq_ncard_Ioo_add_one (hV : Continuous V) {h X : ℝ} (hX : 0 < X)
    (he : basicSolution V odd0 h X = 0) :
    basicSolutionZeroCount V odd0 h X =
        {x | x ∈ Ioo 0 X ∧ basicSolution V odd0 h x = 0}.ncard + 1 := by
  have heq : {x | x ∈ Ioc 0 X ∧ basicSolution V odd0 h x = 0} =
      insert X {x | x ∈ Ioo 0 X ∧ basicSolution V odd0 h x = 0} := by
    ext x
    simp only [mem_ofPred_eq, mem_insert_iff, mem_Ioc, mem_Ioo]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases h2.lt_or_eq with h' | h'
      · exact Or.inr ⟨⟨h1, h'⟩, h3⟩
      · exact Or.inl h'
    · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨⟨hX, le_rfl⟩, he⟩
      · exact ⟨⟨h1, h2.le⟩, h3⟩
  simp only [basicSolutionZeroCount]
  rw [heq, Set.ncard_insert_of_notMem (by simp) (basicSolution_zeros_Ioo_finite hV h 0 X)]

/-- If the basic solution does not vanish at `X`, its zero count is the number of zeros in
`(0, X)`. -/
lemma basicSolutionZeroCount_eq_ncard_Ioo {h X : ℝ} (he : basicSolution V odd0 h X ≠ 0) :
    basicSolutionZeroCount V odd0 h X = {x | x ∈ Ioo 0 X ∧ basicSolution V odd0 h x = 0}.ncard := by
  simp only [basicSolutionZeroCount]
  congr 1
  ext x
  simp only [mem_ofPred_eq, mem_Ioc, mem_Ioo]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, lt_of_le_of_ne h2 fun h' => he (h' ▸ h3)⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, h2.le⟩, h3⟩

/-- Monotonicity of the zero count in the parameter (Sturm comparison). -/
lemma basicSolutionZeroCount_add_le_ncard_Ioo_of_lt (hV : Continuous V) {h₁ h₂ X : ℝ}
    (hh : h₁ < h₂) (hX : 0 < X) :
    basicSolutionZeroCount V odd0 h₁ X +
        (if deriv (basicSolution V odd0 h₁) X = 0 ∧ deriv (basicSolution V odd0 h₂) X = 0 ∧
        basicSolution V odd0 h₁ X ≠ 0 then 1 else 0) ≤
      {x | x ∈ Ioo 0 X ∧ basicSolution V odd0 h₂ x = 0}.ncard :=
  sturm_comparison_ncard_zeros_le hh hX (hasDerivAt_basicSolution hV h₁)
      (hasDerivAt_deriv_basicSolution hV h₁) (hasDerivAt_basicSolution hV h₂)
    (hasDerivAt_deriv_basicSolution hV h₂) (basicSolution_wronskian_zero_eq_zero hV h₁ h₂)
        (basicSolution_zeros_Ioc_finite hV h₁ 0 X)
    (basicSolution_zeros_Ioo_finite hV h₂ 0 X)

end Osc

end ODE
