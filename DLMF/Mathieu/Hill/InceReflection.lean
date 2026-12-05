/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Hill.Basic
import DLMF.Mathieu.Basic.InceParity
import DLMF.Mathieu.Basic.InceEquation
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import DLMFMathlib.Analysis.ODE.AnalyticZeroUniqueness

/-!
# Change of sign of `ξ` for the Ince polynomials (DLMF 28.31.19–28.31.20)

The reflection `z ↦ ½π - z` maps solutions of Ince's equation 28.31.3 with parameter `ξ` to
solutions with parameter `-ξ` and the same `η`, preserves the cosine Ince polynomials of even
degree and the sine ones of even degree, exchanges the cosine and sine Ince polynomials of odd
degree, and preserves the number of zeros in `[0, π)`. Hence `a_p^m(-ξ)` and `b_p^m(-ξ)` equal
`a_p^m(ξ)`, `b_p^m(ξ)` (`p` even) or `b_p^m(ξ)`, `a_p^m(ξ)` (`p` odd).

For the Ince polynomials themselves the normalization 28.31.12 is preserved, and the sign
conditions `C_p^m(0, -ξ) > 0`, `S_p^m'(0, -ξ) > 0` become sign conditions at `½π` for the
polynomials at `ξ`. These follow from a sign count: with simple zeros, symmetric about `½π`, and
`m` zeros in `[0, π)`, a function changes sign exactly at its zeros in `(0, ½π)`, of which there
are `⌊m/2⌋`. This gives 28.31.19–28.31.20 from the characterization of the Ince polynomials
(`inceC_spec`, `inceS_spec` in `DLMF.Mathieu.Hill.IncePolynomials`), which enters as a
hypothesis.

## Main results

* `inceA_neg_of_even`, `inceB_neg_of_even`, `inceA_inceB_neg_of_odd`: the eigenvalues at `-ξ`.
* `paraboloidalHc_neg_xi_of_spec`, `paraboloidalHs_neg_xi_of_spec`: DLMF 28.31.19–28.31.20,
  given the statements of `inceC_spec` and `inceS_spec`.
* `paraboloidal_asymptotic_neg_of_spec`: the asymptotic behaviour at `-ξ` (§28.31(iii), second
  paragraph, corrected form) from the behaviour at `ξ` (first paragraph) and the reflection
  formulas. For the other periodic solutions this uses that a nonzero even or odd `2π`-periodic
  solution of the Whittaker–Hill equation is even or odd about `½π` as well (uniqueness of
  solutions with given Cauchy data).
-/

public noncomputable section

open Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology Classical

namespace DLMF.Mathieu

/-! ### Sign changes at simple zeros of a real function -/

/-- Near a zero `x₀` of `u` with derivative `d`, `(u x / (x - x₀)) d > 0` for `x ≠ x₀` close
to `x₀`. -/
private lemma eventually_pos_slope_mul {u : ℝ → ℝ} {x₀ d : ℝ} (hu : HasDerivAt u d x₀)
    (h0 : u x₀ = 0) (hd : d ≠ 0) : ∀ᶠ x in 𝓝[≠] x₀, 0 < u x / (x - x₀) * d := by
  have h := (hasDerivAt_iff_tendsto_slope.mp hu).mul_const d
  filter_upwards [h.eventually (lt_mem_nhds (mul_self_pos.mpr hd))] with x hx
  simpa [slope_def_field, h0] using hx

/-- At a simple zero `x₀`, a function of sign `t` just left of `x₀` has sign `-t` just right
of `x₀`, and `t d < 0` for its derivative `d`. -/
private lemma sign_cross_of_hasDerivAt {u : ℝ → ℝ} {x₀ d t : ℝ} (hu : HasDerivAt u d x₀)
    (h0 : u x₀ = 0) (hd : d ≠ 0) (ht : ∀ᶠ x in 𝓝[<] x₀, 0 < t * u x) :
    t * d < 0 ∧ ∀ᶠ x in 𝓝[>] x₀, 0 < -t * u x := by
  have hE := eventually_pos_slope_mul hu h0 hd
  have htd : t * d < 0 := by
    obtain ⟨x, hx1, hx2, hx3⟩ :=
      (ht.and ((hE.filter_mono (nhdsLT_le_nhdsNE x₀)).and self_mem_nhdsWithin)).exists
    have hneg : x - x₀ < 0 := sub_neg.mpr hx3
    rw [div_mul_eq_mul_div, div_pos_iff] at hx2
    rcases hx2 with ⟨_, h⟩ | ⟨h, _⟩
    · linarith
    · have : 0 < -(t * d) * (u x * u x) := by nlinarith [mul_pos hx1 (neg_pos.mpr h)]
      have := (mul_pos_iff_of_pos_right (mul_self_pos.mpr (fun h0 => by simp [h0] at hx1))).mp
        this
      linarith
  refine ⟨htd, ?_⟩
  filter_upwards [hE.filter_mono (nhdsGT_le_nhdsNE x₀), self_mem_nhdsWithin] with x hx2 hx3
  have hpos : 0 < x - x₀ := sub_pos.mpr hx3
  rw [div_mul_eq_mul_div, div_pos_iff_of_pos_right hpos] at hx2
  have : 0 < (-t * u x) * (d * d) := by nlinarith [mul_pos hx2 (neg_pos.mpr htd)]
  exact (mul_pos_iff_of_pos_right (mul_self_pos.mpr hd)).mp this

/-- A continuous function without zeros on `(a, b)` and of sign `s` just right of `a` has sign
`s` on all of `(a, b)`. -/
private lemma pos_of_forall_ne_zero {u : ℝ → ℝ} {a b s : ℝ} (hab : a < b)
    (hu : ContinuousOn u (Ioo a b)) (hz : ∀ x ∈ Ioo a b, u x ≠ 0)
    (hs : ∀ᶠ x in 𝓝[>] a, 0 < s * u x) : ∀ x ∈ Ioo a b, 0 < s * u x := by
  obtain ⟨x₁, hx₁, hx₁'⟩ := (hs.and (Ioo_mem_nhdsGT hab)).exists
  intro y hy
  by_contra hneg
  obtain ⟨w, hw, hw0⟩ := isPreconnected_Ioo.intermediate_value hy hx₁'
    (continuousOn_const.mul hu) ⟨not_lt.mp hneg, hx₁.le⟩
  have hs0 : s ≠ 0 := by rintro rfl; simp at hx₁
  exact hz w hw (by simpa [hs0] using hw0)

/-- **Sign count.** If the zeros of a continuous `u` in `(a, b)` form a finite set `Z` of
simple zeros, and `u` has sign `s` just right of `a`, then `u` has sign `(-1)^{#Z} s` just
left of `b`. -/
private lemma eventually_sign_of_simple_zeros {u : ℝ → ℝ} (hu : Continuous u) (Z : Finset ℝ) :
    ∀ a b s : ℝ, a < b → (∀ x, x ∈ Z ↔ x ∈ Ioo a b ∧ u x = 0) →
      (∀ x ∈ Z, ∃ d ≠ 0, HasDerivAt u d x) → (∀ᶠ x in 𝓝[>] a, 0 < s * u x) →
      ∀ᶠ x in 𝓝[<] b, 0 < (-1) ^ Z.card * s * u x := by
  classical
  induction Z using Finset.induction_on_max with
  | empty =>
    intro a b s hab hZ _ hs
    have h := pos_of_forall_ne_zero hab hu.continuousOn
      (fun x hx h => by simpa using (hZ x).mpr ⟨hx, h⟩) hs
    filter_upwards [Ioo_mem_nhdsLT hab] with x hx
    simpa using h x hx
  | insert z₀ Z hlt ih =>
    intro a b s _ hZ hd hs
    obtain ⟨hz₀, hu₀⟩ := (hZ z₀).mp (Finset.mem_insert_self _ _)
    have hnot : z₀ ∉ Z := fun h => lt_irrefl _ (hlt z₀ h)
    have hZ' : ∀ x, x ∈ Z ↔ x ∈ Ioo a z₀ ∧ u x = 0 := fun x => by
      refine ⟨fun hx => ?_, fun ⟨hx, hx0⟩ => ?_⟩
      · obtain ⟨hx1, hx2⟩ := (hZ x).mp (Finset.mem_insert_of_mem hx)
        exact ⟨⟨hx1.1, hlt x hx⟩, hx2⟩
      · rcases Finset.mem_insert.mp ((hZ x).mpr ⟨⟨hx.1, hx.2.trans hz₀.2⟩, hx0⟩) with h | h
        · exact absurd h hx.2.ne
        · exact h
    have hleft := ih a z₀ s hz₀.1 hZ' (fun x hx => hd x (Finset.mem_insert_of_mem hx)) hs
    obtain ⟨d, hd0, hdu⟩ := hd z₀ (Finset.mem_insert_self _ _)
    have hright := (sign_cross_of_hasDerivAt hdu hu₀ hd0 hleft).2
    have hpos := pos_of_forall_ne_zero hz₀.2 hu.continuousOn (fun x hx h => by
      rcases Finset.mem_insert.mp ((hZ x).mpr ⟨⟨hz₀.1.trans hx.1, hx.2⟩, h⟩) with h' | h'
      · exact hx.1.ne' h'
      · exact lt_asymm hx.1 (hlt x h')) hright
    filter_upwards [Ioo_mem_nhdsLT hz₀.2] with x hx
    rw [Finset.card_insert_of_notMem hnot, pow_succ]
    linarith [hpos x hx]

/-- The zeros of a continuous function in a compact interval are finitely many when each of
them is simple. -/
private lemma finite_zeros_of_simple {u : ℝ → ℝ} {a b : ℝ} (hu : Continuous u)
    (hd : ∀ x ∈ Icc a b, u x = 0 → ∃ d ≠ 0, HasDerivAt u d x) :
    {x | x ∈ Icc a b ∧ u x = 0}.Finite := by
  by_contra hinf
  obtain ⟨x, hx, hacc⟩ :=
    Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc
      (fun y (hy : y ∈ {x | x ∈ Icc a b ∧ u x = 0}) => hy.1)
  have hcl : x ∈ closure {x | x ∈ Icc a b ∧ u x = 0} :=
    mem_closure_iff_clusterPt.mpr hacc.clusterPt
  have hx0 : u x = 0 :=
    (closure_minimal (s := {x | x ∈ Icc a b ∧ u x = 0}) (t := {x | u x = 0})
      (fun y hy => hy.2) (isClosed_eq hu continuous_const) hcl :)
  obtain ⟨d, hd0, hdx⟩ := hd x hx hx0
  rw [accPt_iff_frequently_nhdsNE] at hacc
  obtain ⟨y, hy1, hy2⟩ := (hacc.and_eventually (eventually_pos_slope_mul hdx hx0 hd0)).exists
  simp [hy1.2] at hy2


/-- **Half count.** For `u` with `u(π - x) = 0 ↔ u(x) = 0`, the zeros in `[0, π)` are the
zeros in `(0, ½π)` and their mirror images, together with `0` and `½π` when these are zeros. -/
private lemma ncard_zeros_Ico_eq {u : ℝ → ℝ} (hsym : ∀ x, u (Real.pi - x) = 0 ↔ u x = 0)
    (hL : {x | x ∈ Ioo 0 (Real.pi / 2) ∧ u x = 0}.Finite) :
    {x | x ∈ Ico 0 Real.pi ∧ u x = 0}.ncard =
      2 * {x | x ∈ Ioo 0 (Real.pi / 2) ∧ u x = 0}.ncard + (if u 0 = 0 then 1 else 0) +
        (if u (Real.pi / 2) = 0 then 1 else 0) := by
  set L := {x | x ∈ Ioo 0 (Real.pi / 2) ∧ u x = 0}
  set R := (fun x => Real.pi - x) '' L
  set E₀ := {x : ℝ | x = 0 ∧ u x = 0}
  set E₁ := {x : ℝ | x = Real.pi / 2 ∧ u x = 0}
  have hπ := Real.pi_pos
  have hS : {x | x ∈ Ico 0 Real.pi ∧ u x = 0} = (L ∪ R) ∪ (E₀ ∪ E₁) := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_Ico, mem_Ioo, L, R, E₀, E₁, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases h1.eq_or_lt with h | h
      · exact Or.inr (Or.inl ⟨h.symm, h3⟩)
      rcases lt_trichotomy x (Real.pi / 2) with h' | h' | h'
      · exact Or.inl (Or.inl ⟨⟨h, h'⟩, h3⟩)
      · exact Or.inr (Or.inr ⟨h', h3⟩)
      · refine Or.inl (Or.inr ⟨Real.pi - x, ⟨⟨by linarith, by linarith⟩, ?_⟩, by ring⟩)
        exact (hsym x).mpr h3
    · rintro ((⟨⟨h1, h2⟩, h3⟩ | ⟨y, ⟨⟨h1, h2⟩, h3⟩, rfl⟩) | (⟨rfl, h3⟩ | ⟨rfl, h3⟩))
      · exact ⟨⟨h1.le, by linarith⟩, h3⟩
      · exact ⟨⟨by linarith, by linarith⟩, (hsym y).mpr h3⟩
      · exact ⟨⟨le_rfl, hπ⟩, h3⟩
      · exact ⟨⟨by linarith, by linarith⟩, h3⟩
  have hR : R.ncard = L.ncard :=
    ncard_image_of_injective _ (fun a b h => by simpa using h)
  have hE₀ : E₀.ncard = if u 0 = 0 then 1 else 0 := by
    split_ifs with h
    · rw [show E₀ = {0} from ext fun x => ⟨fun hx => hx.1, fun hx => ⟨hx, hx ▸ h⟩⟩,
        ncard_singleton]
    · rw [show E₀ = ∅ from ext fun x => ⟨fun hx => h (hx.1 ▸ hx.2), fun hx => hx.elim⟩,
        ncard_empty]
  have hE₁ : E₁.ncard = if u (Real.pi / 2) = 0 then 1 else 0 := by
    split_ifs with h
    · rw [show E₁ = {Real.pi / 2} from ext fun x => ⟨fun hx => hx.1, fun hx => ⟨hx, hx ▸ h⟩⟩,
        ncard_singleton]
    · rw [show E₁ = ∅ from ext fun x => ⟨fun hx => h (hx.1 ▸ hx.2), fun hx => hx.elim⟩,
        ncard_empty]
  have hE₀f : E₀.Finite := (finite_singleton 0).subset fun x hx => hx.1
  have hE₁f : E₁.Finite := (finite_singleton (Real.pi / 2)).subset fun x hx => hx.1
  have hdLR : Disjoint L R := by
    rw [disjoint_left]
    rintro x ⟨⟨_, h2⟩, _⟩ ⟨y, ⟨⟨_, h4⟩, _⟩, rfl⟩
    linarith
  have hdE : Disjoint E₀ E₁ := by
    rw [disjoint_left]
    rintro x ⟨rfl, _⟩ ⟨h, _⟩
    linarith
  have hdLRE : Disjoint (L ∪ R) (E₀ ∪ E₁) := by
    rw [disjoint_left]
    rintro x (⟨⟨h1, h2⟩, _⟩ | ⟨y, ⟨⟨_, h4⟩, _⟩, rfl⟩) (⟨h5, _⟩ | ⟨h5, _⟩) <;>
      beta_reduce at * <;> linarith
  rw [hS, ncard_union_eq hdLRE (hL.union (hL.image _)) (hE₀f.union hE₁f),
    ncard_union_eq hdLR hL (hL.image _), ncard_union_eq hdE hE₀f hE₁f, hR, hE₀, hE₁]
  ring

/-- Reflection in `¼π` preserves the number of zeros in `[0, π)` of a function whose zeros are
invariant under translation by `π`. -/
private lemma zerosIco_comp_pi_div_two_sub {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, f (z + Real.pi) = 0 ↔ f z = 0) :
    {x : ℝ | x ∈ Ico 0 Real.pi ∧ f (Real.pi / 2 - x) = 0}.ncard =
      {x : ℝ | x ∈ Ico 0 Real.pi ∧ f x = 0}.ncard := by
  have hπ := Real.pi_pos
  refine ncard_congr (fun x _ => if x ≤ Real.pi / 2 then Real.pi / 2 - x
    else 3 * Real.pi / 2 - x) ?_ ?_ ?_
  · rintro x ⟨⟨h1, h2⟩, h3⟩
    split_ifs with h
    · exact ⟨⟨by linarith, by linarith⟩, by push_cast; exact h3⟩
    · refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rw [← hf] at h3
      push_cast
      convert h3 using 2; ring
  · rintro a b ⟨⟨ha1, ha2⟩, _⟩ ⟨⟨hb1, hb2⟩, _⟩ h
    split_ifs at h <;> linarith
  · rintro y ⟨⟨h1, h2⟩, h3⟩
    by_cases hy : y ≤ Real.pi / 2
    · refine ⟨Real.pi / 2 - y, ⟨⟨by linarith, by linarith⟩, ?_⟩, ?_⟩
      · push_cast; convert h3 using 2; ring
      · split_ifs with h'
        · ring
        · exact absurd (by linarith) h'
    · refine ⟨3 * Real.pi / 2 - y, ⟨⟨by linarith, by linarith⟩, ?_⟩, ?_⟩
      · rw [← hf]; push_cast; convert h3 using 2; ring
      · split_ifs with h'
        · linarith
        · ring


/-! ### Reflection in `¼π` -/

/-- `cos(k(½π - z)) = cos(½kπ) cos(kz) + sin(½kπ) sin(kz)`. -/
private lemma cos_natCast_mul_pi_div_two_sub (k : ℕ) (z : ℂ) :
    Complex.cos (k * (Real.pi / 2 - z)) =
      Real.cos (k * Real.pi / 2) * Complex.cos (k * z) +
        Real.sin (k * Real.pi / 2) * Complex.sin (k * z) := by
  rw [show (k : ℂ) * (Real.pi / 2 - z) = ((k * Real.pi / 2 : ℝ) : ℂ) - k * z by push_cast; ring,
    Complex.cos_sub, ← ofReal_cos, ← ofReal_sin]

/-- `sin(k(½π - z)) = sin(½kπ) cos(kz) - cos(½kπ) sin(kz)`. -/
private lemma sin_natCast_mul_pi_div_two_sub (k : ℕ) (z : ℂ) :
    Complex.sin (k * (Real.pi / 2 - z)) =
      Real.sin (k * Real.pi / 2) * Complex.cos (k * z) -
        Real.cos (k * Real.pi / 2) * Complex.sin (k * z) := by
  rw [show (k : ℂ) * (Real.pi / 2 - z) = ((k * Real.pi / 2 : ℝ) : ℂ) - k * z by push_cast; ring,
    Complex.sin_sub, ← ofReal_cos, ← ofReal_sin]

/-- `sin(½kπ) = 0` for even `k` and `cos(½kπ) = 0` for odd `k`. -/
private lemma sin_cos_natCast_mul_pi_div_two (k : ℕ) :
    (k % 2 = 0 → Real.sin (k * Real.pi / 2) = 0) ∧
      (k % 2 = 1 → Real.cos (k * Real.pi / 2) = 0) := by
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
    rw [show ((2 * j : ℕ) : ℝ) * Real.pi / 2 = j * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]
  · obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
    rw [show ((2 * j + 1 : ℕ) : ℝ) * Real.pi / 2 = j * Real.pi + Real.pi / 2 by push_cast; ring,
      Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]

/-- Reflection in `¼π` of a cosine Ince polynomial of even degree. -/
private lemma IsInceCosPoly.comp_pi_div_two_sub_of_even {p : ℕ} {f : ℂ → ℂ}
    (hf : IsInceCosPoly p f) (hp : p % 2 = 0) :
    IsInceCosPoly p (fun z => f (Real.pi / 2 - z)) := by
  obtain ⟨A, hA⟩ := hf
  refine ⟨fun k => A k * Real.cos (k * Real.pi / 2), fun z => ?_⟩
  dsimp only; rw [hA]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [cos_natCast_mul_pi_div_two_sub,
    (sin_cos_natCast_mul_pi_div_two k).1 (hp ▸ (Finset.mem_filter.mp hk).2)]
  push_cast; ring

/-- Reflection in `¼π` maps a cosine Ince polynomial of odd degree to a sine one. -/
private lemma IsInceCosPoly.comp_pi_div_two_sub_of_odd {p : ℕ} {f : ℂ → ℂ}
    (hf : IsInceCosPoly p f) (hp : p % 2 = 1) :
    IsInceSinPoly p (fun z => f (Real.pi / 2 - z)) := by
  obtain ⟨A, hA⟩ := hf
  refine ⟨fun k => A k * Real.sin (k * Real.pi / 2), fun z => ?_⟩
  dsimp only; rw [hA]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [cos_natCast_mul_pi_div_two_sub,
    (sin_cos_natCast_mul_pi_div_two k).2 (hp ▸ (Finset.mem_filter.mp hk).2)]
  push_cast; ring

/-- Reflection in `¼π` maps a sine Ince polynomial of odd degree to a cosine one. -/
private lemma IsInceSinPoly.comp_pi_div_two_sub_of_odd {p : ℕ} {f : ℂ → ℂ}
    (hf : IsInceSinPoly p f) (hp : p % 2 = 1) :
    IsInceCosPoly p (fun z => f (Real.pi / 2 - z)) := by
  obtain ⟨B, hB⟩ := hf
  refine ⟨fun k => B k * Real.sin (k * Real.pi / 2), fun z => ?_⟩
  dsimp only; rw [hB]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [sin_natCast_mul_pi_div_two_sub,
    (sin_cos_natCast_mul_pi_div_two k).2 (hp ▸ (Finset.mem_filter.mp hk).2)]
  push_cast; ring

/-- Reflection in `¼π` of a sine Ince polynomial of even degree. -/
private lemma IsInceSinPoly.comp_pi_div_two_sub_of_even {p : ℕ} {f : ℂ → ℂ}
    (hf : IsInceSinPoly p f) (hp : p % 2 = 0) :
    IsInceSinPoly p (fun z => f (Real.pi / 2 - z)) := by
  obtain ⟨B, hB⟩ := hf
  refine ⟨fun k => -(B k * Real.cos (k * Real.pi / 2)), fun z => ?_⟩
  dsimp only; rw [hB]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [sin_natCast_mul_pi_div_two_sub,
    (sin_cos_natCast_mul_pi_div_two k).1 (hp ▸ (Finset.mem_filter.mp hk).2)]
  push_cast; ring

/-- Reflection in `¼π` maps a solution of Ince's equation 28.31.3 with parameter `ξ` to one with
parameter `-ξ` and the same `η`, `p`. -/
private lemma IsInceSolution.comp_pi_div_two_sub {ξ η p : ℂ} {f : ℂ → ℂ}
    (hf : IsInceSolution ξ η p f) :
    IsInceSolution (-ξ) η p (fun z => f (Real.pi / 2 - z)) := by
  have hdg : deriv (fun z => f (Real.pi / 2 - z)) = fun z => -deriv f (Real.pi / 2 - z) :=
    funext fun z => deriv_comp_const_sub _ _ _
  refine ⟨hf.1.comp (differentiable_const _ |>.sub differentiable_id), fun z => ?_⟩
  rw [hdg]
  have h := ((hf.2 (Real.pi / 2 - z)).comp z ((hasDerivAt_id z).const_sub _)).neg
  have hs : Complex.sin (2 * (Real.pi / 2 - z)) = Complex.sin (2 * z) := by
    rw [show 2 * ((Real.pi : ℂ) / 2 - z) = Real.pi - 2 * z by ring, Complex.sin_pi_sub]
  have hc : Complex.cos (2 * (Real.pi / 2 - z)) = -Complex.cos (2 * z) := by
    rw [show 2 * ((Real.pi : ℂ) / 2 - z) = Real.pi - 2 * z by ring, Complex.cos_pi_sub]
  refine h.congr_deriv ?_
  rw [hs, hc]
  ring

/-- `cos(kπ) = (-1)^k` and `sin(kπ) = 0` over `ℂ`. -/
private lemma cos_sin_natCast_mul_pi' (k : ℕ) :
    Complex.cos (k * Real.pi) = (-1) ^ k ∧ Complex.sin (k * Real.pi) = 0 := by
  constructor
  · rw [← ofReal_natCast, ← ofReal_mul, ← ofReal_cos, Real.cos_nat_mul_pi]; push_cast; rfl
  · rw [← ofReal_natCast, ← ofReal_mul, ← ofReal_sin, Real.sin_nat_mul_pi]; simp

/-- `(-1)^k = (-1)^p` for `k ≡ p (mod 2)`. -/
private lemma neg_one_pow_eq_of_mod_two {k p : ℕ} (h : k % 2 = p % 2) :
    (-1 : ℂ) ^ k = (-1) ^ p := by
  rw [neg_one_pow_eq_pow_mod_two (n := k), neg_one_pow_eq_pow_mod_two (n := p), h]

/-- A cosine Ince polynomial satisfies `f(z + π) = (-1)^p f(z)`. -/
private lemma IsInceCosPoly.add_pi {p : ℕ} {f : ℂ → ℂ} (hf : IsInceCosPoly p f) (z : ℂ) :
    f (z + Real.pi) = (-1) ^ p * f z := by
  obtain ⟨A, hA⟩ := hf
  rw [hA, hA, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨hc, hs⟩ := cos_sin_natCast_mul_pi' k
  rw [mul_add, Complex.cos_add, hc, hs,
    neg_one_pow_eq_of_mod_two (Finset.mem_filter.mp hk).2]; ring

/-- A sine Ince polynomial satisfies `f(z + π) = (-1)^p f(z)`. -/
private lemma IsInceSinPoly.add_pi {p : ℕ} {f : ℂ → ℂ} (hf : IsInceSinPoly p f) (z : ℂ) :
    f (z + Real.pi) = (-1) ^ p * f z := by
  obtain ⟨B, hB⟩ := hf
  rw [hB, hB, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨hc, hs⟩ := cos_sin_natCast_mul_pi' k
  rw [mul_add, Complex.sin_add, hc, hs,
    neg_one_pow_eq_of_mod_two (Finset.mem_filter.mp hk).2]; ring

/-- A cosine Ince polynomial satisfies `f(π - z) = (-1)^p f(z)`. -/
private lemma IsInceCosPoly.pi_sub' {p : ℕ} {f : ℂ → ℂ} (hf : IsInceCosPoly p f) (z : ℂ) :
    f (Real.pi - z) = (-1) ^ p * f z := by
  rw [sub_eq_neg_add, hf.add_pi, hf.neg_eq]

/-- A sine Ince polynomial satisfies `f(π - z) = -(-1)^p f(z)`. -/
private lemma IsInceSinPoly.pi_sub' {p : ℕ} {f : ℂ → ℂ} (hf : IsInceSinPoly p f) (z : ℂ) :
    f (Real.pi - z) = -(-1) ^ p * f z := by
  rw [sub_eq_neg_add, hf.add_pi, hf.neg_eq]; ring


/-! ### Change of sign of `ξ` in the eigenvalues -/

/-- Reflection in `¼π` maps a nontrivial solution of 28.31.3 with parameter `ξ` and `m` zeros in
`[0, π)` to one with parameter `-ξ`, the same `η` and the same number of zeros. -/
private lemma exists_inceSolution_reflect {T₁ T₂ : (ℂ → ℂ) → Prop} {p m : ℕ} {ξ η : ℝ}
    (hT : ∀ f, T₁ f → T₂ (fun z => f (Real.pi / 2 - z)))
    (hper : ∀ f, T₁ f → ∀ z : ℂ, f (z + Real.pi) = 0 ↔ f z = 0)
    (h : ∃ f : ℂ → ℂ, T₁ f ∧ (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η p f ∧ zerosIco f = m) :
    ∃ f : ℂ → ℂ, T₂ f ∧ (∃ z, f z ≠ 0) ∧ IsInceSolution ((-ξ : ℝ) : ℂ) η p f ∧
      zerosIco f = m := by
  obtain ⟨f, hf, ⟨z, hz⟩, hs, hzc⟩ := h
  refine ⟨_, hT f hf, ⟨Real.pi / 2 - z, by simpa using hz⟩, ?_, ?_⟩
  · push_cast; exact hs.comp_pi_div_two_sub
  · rw [zerosIco_def]
    exact (zerosIco_comp_pi_div_two_sub (hper f hf)).trans hzc

/-- Zeros of a cosine Ince polynomial are invariant under translation by `π`. -/
private lemma IsInceCosPoly.add_pi_eq_zero_iff {p : ℕ} {f : ℂ → ℂ} (hf : IsInceCosPoly p f)
    (z : ℂ) : f (z + Real.pi) = 0 ↔ f z = 0 := by
  simp [hf.add_pi]

/-- Zeros of a sine Ince polynomial are invariant under translation by `π`. -/
private lemma IsInceSinPoly.add_pi_eq_zero_iff {p : ℕ} {f : ℂ → ℂ} (hf : IsInceSinPoly p f)
    (z : ℂ) : f (z + Real.pi) = 0 ↔ f z = 0 := by
  simp [hf.add_pi]

/-- `a_p^m(-ξ) = a_p^m(ξ)` for even `p`. -/
theorem inceA_neg_of_even {p : ℕ} (hp : p % 2 = 0) (m : ℕ) (ξ : ℝ) :
    inceA p m (-ξ) = inceA p m ξ := by
  have key : ∀ ξ' η : ℝ, (∃ f : ℂ → ℂ, IsInceCosPoly p f ∧ (∃ z, f z ≠ 0) ∧
      IsInceSolution ξ' η p f ∧ zerosIco f = m) → ∃ f : ℂ → ℂ, IsInceCosPoly p f ∧
      (∃ z, f z ≠ 0) ∧ IsInceSolution ((-ξ' : ℝ) : ℂ) η p f ∧ zerosIco f = m :=
    fun _ _ => exists_inceSolution_reflect (fun _ hf => hf.comp_pi_div_two_sub_of_even hp)
      (fun _ hf => hf.add_pi_eq_zero_iff)
  have hiff : ∀ η : ℝ, (∃ f : ℂ → ℂ, IsInceCosPoly p f ∧ (∃ z, f z ≠ 0) ∧
      IsInceSolution ((-ξ : ℝ) : ℂ) η p f ∧ zerosIco f = m) ↔ ∃ f : ℂ → ℂ, IsInceCosPoly p f ∧
      (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η p f ∧ zerosIco f = m := fun η =>
    ⟨fun h => by simpa only [neg_neg] using key (-ξ) η h, key ξ η⟩
  simp only [inceA_def, hiff]


/-- `a_p^m(-ξ) = b_p^m(ξ)` and `b_p^m(-ξ) = a_p^m(ξ)` for odd `p`. -/
theorem inceA_inceB_neg_of_odd {p : ℕ} (hp : p % 2 = 1) (m : ℕ) (ξ : ℝ) :
    inceA p m (-ξ) = inceB p m ξ ∧ inceB p m (-ξ) = inceA p m ξ := by
  have keyCS : ∀ ξ' η : ℝ, (∃ f : ℂ → ℂ, IsInceCosPoly p f ∧ (∃ z, f z ≠ 0) ∧
      IsInceSolution ξ' η p f ∧ zerosIco f = m) → ∃ f : ℂ → ℂ, IsInceSinPoly p f ∧
      (∃ z, f z ≠ 0) ∧ IsInceSolution ((-ξ' : ℝ) : ℂ) η p f ∧ zerosIco f = m :=
    fun _ _ => exists_inceSolution_reflect (fun _ hf => hf.comp_pi_div_two_sub_of_odd hp)
      (fun _ hf => hf.add_pi_eq_zero_iff)
  have keySC : ∀ ξ' η : ℝ, (∃ f : ℂ → ℂ, IsInceSinPoly p f ∧ (∃ z, f z ≠ 0) ∧
      IsInceSolution ξ' η p f ∧ zerosIco f = m) → ∃ f : ℂ → ℂ, IsInceCosPoly p f ∧
      (∃ z, f z ≠ 0) ∧ IsInceSolution ((-ξ' : ℝ) : ℂ) η p f ∧ zerosIco f = m :=
    fun _ _ => exists_inceSolution_reflect (fun _ hf => hf.comp_pi_div_two_sub_of_odd hp)
      (fun _ hf => hf.add_pi_eq_zero_iff)
  have hCS : ∀ η : ℝ, (∃ f : ℂ → ℂ, IsInceCosPoly p f ∧ (∃ z, f z ≠ 0) ∧
      IsInceSolution ((-ξ : ℝ) : ℂ) η p f ∧ zerosIco f = m) ↔ ∃ f : ℂ → ℂ, IsInceSinPoly p f ∧
      (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η p f ∧ zerosIco f = m := fun η =>
    ⟨fun h => by simpa only [neg_neg] using keyCS (-ξ) η h, keySC ξ η⟩
  have hSC : ∀ η : ℝ, (∃ f : ℂ → ℂ, IsInceSinPoly p f ∧ (∃ z, f z ≠ 0) ∧
      IsInceSolution ((-ξ : ℝ) : ℂ) η p f ∧ zerosIco f = m) ↔ ∃ f : ℂ → ℂ, IsInceCosPoly p f ∧
      (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η p f ∧ zerosIco f = m := fun η =>
    ⟨fun h => by simpa only [neg_neg] using keySC (-ξ) η h, keyCS ξ η⟩
  exact ⟨by simp only [inceA_def, inceB_def, hCS], by simp only [inceA_def, inceB_def, hSC]⟩

/-- `b_p^m(-ξ) = b_p^m(ξ)` for even `p`. -/
theorem inceB_neg_of_even {p : ℕ} (hp : p % 2 = 0) (m : ℕ) (ξ : ℝ) :
    inceB p m (-ξ) = inceB p m ξ := by
  have key : ∀ ξ' η : ℝ, (∃ f : ℂ → ℂ, IsInceSinPoly p f ∧ (∃ z, f z ≠ 0) ∧
      IsInceSolution ξ' η p f ∧ zerosIco f = m) → ∃ f : ℂ → ℂ, IsInceSinPoly p f ∧
      (∃ z, f z ≠ 0) ∧ IsInceSolution ((-ξ' : ℝ) : ℂ) η p f ∧ zerosIco f = m :=
    fun _ _ => exists_inceSolution_reflect (fun _ hf => hf.comp_pi_div_two_sub_of_even hp)
      (fun _ hf => hf.add_pi_eq_zero_iff)
  have hiff : ∀ η : ℝ, (∃ f : ℂ → ℂ, IsInceSinPoly p f ∧ (∃ z, f z ≠ 0) ∧
      IsInceSolution ((-ξ : ℝ) : ℂ) η p f ∧ zerosIco f = m) ↔ ∃ f : ℂ → ℂ, IsInceSinPoly p f ∧
      (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η p f ∧ zerosIco f = m := fun η =>
    ⟨fun h => by simpa only [neg_neg] using key (-ξ) η h, key ξ η⟩
  simp only [inceB_def, hiff]

/-! ### Signs at `½π` -/

/-- A cosine Ince polynomial is real on the real axis. -/
private lemma IsInceCosPoly.ofReal_re {p : ℕ} {f : ℂ → ℂ} (hf : IsInceCosPoly p f) (x : ℝ) :
    ((f x).re : ℂ) = f x := by
  obtain ⟨A, hA⟩ := hf
  have h : f x = ((∑ k ∈ inceFrequencies p, A k * Real.cos (k * x) : ℝ) : ℂ) := by
    rw [hA]; push_cast; rfl
  rw [h, Complex.ofReal_re]

/-- A sine Ince polynomial is real on the real axis. -/
private lemma IsInceSinPoly.ofReal_re {p : ℕ} {f : ℂ → ℂ} (hf : IsInceSinPoly p f) (x : ℝ) :
    ((f x).re : ℂ) = f x := by
  obtain ⟨B, hB⟩ := hf
  have h : f x = ((∑ k ∈ inceFrequencies p, B k * Real.sin (k * x) : ℝ) : ℂ) := by
    rw [hB]; push_cast; rfl
  rw [h, Complex.ofReal_re]

/-- For an entire function real on the real axis, the real part on `ℝ` has derivative
`Re f'`, and `f'` is real there. -/
private lemma hasDerivAt_re_of_real {f : ℂ → ℂ} (hd : Differentiable ℂ f)
    (hr : ∀ x : ℝ, ((f x).re : ℂ) = f x) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (f t).re) (deriv f x).re x ∧ ((deriv f x).re : ℂ) = deriv f x := by
  have h1 := (hd x).hasDerivAt.real_of_complex
  refine ⟨h1, ?_⟩
  have h3 := h1.ofReal_comp
  simp only [hr] at h3
  exact h3.unique (hd x).hasDerivAt.comp_ofReal

/-- **Sign at `½π`.** Let `f` be entire and real on `ℝ`, with simple zeros in `[0, π)`, zeros
symmetric under `x ↦ π - x`, and positive just right of `0`. With `N` its number of zeros in
`(0, ½π)`, `f` has sign `(-1)^N` just left of `½π`, and its number of zeros in `[0, π)` is
`2N + [f(0) = 0] + [f(½π) = 0]`. -/
private lemma sign_near_pi_div_two {f : ℂ → ℂ} (hd : Differentiable ℂ f)
    (hr : ∀ x : ℝ, ((f x).re : ℂ) = f x)
    (hsimple : ∀ x : ℝ, x ∈ Ico 0 Real.pi → f x = 0 → deriv f x ≠ 0)
    (hsym : ∀ x : ℝ, f ↑(Real.pi - x) = 0 ↔ f x = 0) (hs : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < (f x).re) :
    ∃ N : ℕ, (∀ᶠ x : ℝ in 𝓝[<] (Real.pi / 2), 0 < (-1) ^ N * (f x).re) ∧
      zerosIco f = 2 * N + (if f 0 = 0 then 1 else 0) +
        (if f ↑(Real.pi / 2) = 0 then 1 else 0) := by
  set u : ℝ → ℝ := fun x => (f x).re
  have hu : Continuous u := continuous_re.comp (hd.continuous.comp continuous_ofReal)
  have hz : ∀ x : ℝ, u x = 0 ↔ f x = 0 := fun x => by
    rw [← hr x]; simp only [u, ofReal_eq_zero]
  have hπ := Real.pi_pos
  have hsimple' : ∀ x ∈ Icc 0 (Real.pi / 2), u x = 0 → ∃ d ≠ 0, HasDerivAt u d x :=
    fun x hx h0 => ⟨(deriv f x).re, fun h => hsimple x ⟨hx.1, by linarith [hx.2]⟩
      ((hz x).mp h0) (by rw [← (hasDerivAt_re_of_real hd hr x).2, h, ofReal_zero]),
      (hasDerivAt_re_of_real hd hr x).1⟩
  have hfin := (finite_zeros_of_simple hu hsimple').subset
    (fun x (hx : x ∈ {x | x ∈ Ioo 0 (Real.pi / 2) ∧ u x = 0}) => ⟨Ioo_subset_Icc_self hx.1, hx.2⟩)
  refine ⟨{x | x ∈ Ioo 0 (Real.pi / 2) ∧ u x = 0}.ncard, ?_, ?_⟩
  · have h := eventually_sign_of_simple_zeros hu hfin.toFinset 0 (Real.pi / 2) 1
      (by positivity) (fun x => by simp) (fun x hx => hsimple' x
        (Ioo_subset_Icc_self ((hfin.mem_toFinset.mp hx).1)) (hfin.mem_toFinset.mp hx).2)
      (by simpa using hs)
    rw [Set.ncard_eq_toFinset_card _ hfin]
    simpa using h
  · have hc := ncard_zeros_Ico_eq (u := u) (fun x => by rw [hz, hz]; exact hsym x) hfin
    rw [zerosIco_def]
    simp only [hz] at hc
    convert hc using 3
    simp only [hz]


/-- Just right of a positive value, `Re f > 0`. -/
private lemma eventually_re_pos_of_re_pos {f : ℂ → ℂ} (hd : Differentiable ℂ f)
    (h0 : 0 < (f 0).re) : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < (f x).re := by
  have hu : Continuous fun x : ℝ => (f x).re :=
    continuous_re.comp (hd.continuous.comp continuous_ofReal)
  exact ((hu.tendsto 0).eventually (lt_mem_nhds (by simpa using h0))).filter_mono
    nhdsWithin_le_nhds

/-- Just right of a zero with positive derivative, `Re f > 0`. -/
private lemma eventually_re_pos_of_deriv_pos {f : ℂ → ℂ} (hd : Differentiable ℂ f)
    (hr : ∀ x : ℝ, ((f x).re : ℂ) = f x) (h0 : f 0 = 0) (hd0 : 0 < (deriv f 0).re) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < (f x).re := by
  have h := eventually_pos_slope_mul (hasDerivAt_re_of_real hd hr 0).1
    (by simp [h0]) hd0.ne'
  filter_upwards [h.filter_mono (nhdsGT_le_nhdsNE 0), self_mem_nhdsWithin] with x hx hx0
  rw [sub_zero, div_mul_eq_mul_div, div_pos_iff_of_pos_right hx0] at hx
  push_cast at hx
  exact pos_of_mul_pos_left hx hd0.le

/-- `Re((-1)^k w) = (-1)^k Re w`. -/
private lemma re_neg_one_pow_mul (k : ℕ) (w : ℂ) : ((-1 : ℂ) ^ k * w).re = (-1) ^ k * w.re := by
  rw [show (-1 : ℂ) ^ k = (((-1 : ℝ) ^ k : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]

/-- **Sign at `½π`, nonzero case.** Under the hypotheses of `sign_near_pi_div_two`, if `f` has
`2k + [f(0) = 0]` zeros in `[0, π)`, then `(-1)^k f(½π) > 0`. -/
private lemma sign_at_pi_div_two_of_ne {f : ℂ → ℂ} (hd : Differentiable ℂ f)
    (hr : ∀ x : ℝ, ((f x).re : ℂ) = f x)
    (hsimple : ∀ x : ℝ, x ∈ Ico 0 Real.pi → f x = 0 → deriv f x ≠ 0)
    (hsym : ∀ x : ℝ, f ↑(Real.pi - x) = 0 ↔ f x = 0) (hs : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < (f x).re)
    {k : ℕ} (hk : zerosIco f = 2 * k + (if f 0 = 0 then 1 else 0)) :
    0 < (-1) ^ k * (f ↑(Real.pi / 2)).re := by
  obtain ⟨N, hev, hc⟩ := sign_near_pi_div_two hd hr hsimple hsym hs
  have hne : f ↑(Real.pi / 2) ≠ 0 := fun h => by
    rw [hk] at hc; split_ifs at hc <;> omega
  have hN : N = k := by
    rw [hk] at hc; split_ifs at hc <;> omega
  subst hN
  have hu : Continuous fun x : ℝ => (f x).re :=
    continuous_re.comp (hd.continuous.comp continuous_ofReal)
  have hle := ge_of_tendsto (((continuous_const.mul hu).tendsto (Real.pi / 2)).mono_left
    nhdsWithin_le_nhds) (hev.mono fun x hx => hx.le)
  refine lt_of_le_of_ne hle (Ne.symm (mul_ne_zero (pow_ne_zero _ (by norm_num)) fun h => hne ?_))
  rw [← hr, h, ofReal_zero]

/-- **Sign at `½π`, zero case.** Under the hypotheses of `sign_near_pi_div_two`, if `f` has
`2k + 1 + [f(0) = 0]` zeros in `[0, π)` and `f(½π) = 0`, then `(-1)^k f'(½π) < 0`. -/
private lemma sign_deriv_at_pi_div_two {f : ℂ → ℂ} (hd : Differentiable ℂ f)
    (hr : ∀ x : ℝ, ((f x).re : ℂ) = f x)
    (hsimple : ∀ x : ℝ, x ∈ Ico 0 Real.pi → f x = 0 → deriv f x ≠ 0)
    (hsym : ∀ x : ℝ, f ↑(Real.pi - x) = 0 ↔ f x = 0) (hs : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < (f x).re)
    (hπ2 : f ↑(Real.pi / 2) = 0)
    {k : ℕ} (hk : zerosIco f = 2 * k + 1 + (if f 0 = 0 then 1 else 0)) :
    0 < -(-1) ^ k * (deriv f ↑(Real.pi / 2)).re := by
  obtain ⟨N, hev, hc⟩ := sign_near_pi_div_two hd hr hsimple hsym hs
  have hN : N = k := by
    rw [hk] at hc; split_ifs at hc <;> omega
  subst hN
  have hπ := Real.pi_pos
  have hD := hasDerivAt_re_of_real hd hr (Real.pi / 2)
  have hdne : (deriv f ↑(Real.pi / 2)).re ≠ 0 := fun h =>
    hsimple _ ⟨by positivity, by linarith⟩ hπ2 (by rw [← hD.2, h, ofReal_zero])
  have := (sign_cross_of_hasDerivAt hD.1 (by rw [hπ2, zero_re]) hdne hev).1
  linarith

/-- A real multiple `(-1)^k f` of a cosine Ince polynomial is one. -/
private lemma IsInceCosPoly.neg_one_pow_mul {p : ℕ} {f : ℂ → ℂ} (hf : IsInceCosPoly p f)
    (k : ℕ) : IsInceCosPoly p (fun z => (-1) ^ k * f z) := by
  obtain ⟨A, hA⟩ := hf
  refine ⟨fun j => (-1) ^ k * A j, fun z => ?_⟩
  dsimp only; rw [hA, Finset.mul_sum]
  push_cast
  simp only [mul_assoc]

/-- A real multiple `(-1)^k f` of a sine Ince polynomial is one. -/
private lemma IsInceSinPoly.neg_one_pow_mul {p : ℕ} {f : ℂ → ℂ} (hf : IsInceSinPoly p f)
    (k : ℕ) : IsInceSinPoly p (fun z => (-1) ^ k * f z) := by
  obtain ⟨B, hB⟩ := hf
  refine ⟨fun j => (-1) ^ k * B j, fun z => ?_⟩
  dsimp only; rw [hB, Finset.mul_sum]
  push_cast
  simp only [mul_assoc]

/-- A constant multiple of a solution of Ince's equation is a solution. -/
private lemma IsInceSolution.const_mul {ξ η p : ℂ} {f : ℂ → ℂ} (hf : IsInceSolution ξ η p f)
    (c : ℂ) : IsInceSolution ξ η p (fun z => c * f z) := by
  have hdc : deriv (fun z => c * f z) = fun z => c * deriv f z :=
    funext fun z => deriv_const_mul c (hf.1 z)
  refine ⟨(differentiable_const c).mul hf.1, fun z => ?_⟩
  rw [hdc]
  exact ((hf.2 z).const_mul c).congr_deriv (by ring)

/-- The normalization integral 28.31.12 is invariant under `f ↦ c f(½π - ·)` with `c² = 1`, for
`2π`-periodic `f`. -/
private lemma integral_sq_comp_pi_div_two_sub {f : ℂ → ℂ} (hf : Function.Periodic f (2 * Real.pi))
    {c : ℂ} (hc : c ^ 2 = 1) :
    ∫ x in (0 : ℝ)..2 * Real.pi, (c * f (Real.pi / 2 - x)) ^ 2 =
      ∫ x in (0 : ℝ)..2 * Real.pi, f x ^ 2 := by
  have h1 : ∀ x : ℝ, (c * f (Real.pi / 2 - x)) ^ 2 =
      (fun y : ℝ => f y ^ 2) (Real.pi / 2 - x) := fun x => by
    simp only [mul_pow, hc, one_mul]; push_cast; rfl
  simp_rw [h1]
  rw [intervalIntegral.integral_comp_sub_left (fun y : ℝ => f y ^ 2)]
  have hper : Function.Periodic (fun y : ℝ => f y ^ 2) (2 * Real.pi) := fun y => by
    simp only; push_cast; rw [hf]
  have h2 := hper.intervalIntegral_add_eq (Real.pi / 2 - 2 * Real.pi) 0
  rwa [show Real.pi / 2 - 2 * Real.pi + 2 * Real.pi = Real.pi / 2 - 0 by ring, zero_add] at h2

/-- `((-1)^k)² = 1`. -/
private lemma neg_one_pow_sq (k : ℕ) : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

/-- `C_p^m(·, ξ)` is the only function with the defining properties of `inceC`, once
`C_p^m(·, ξ)` itself satisfies the normalization 28.31.12. -/
private lemma inceC_eq_of {p m : ℕ} {ξ : ℝ}
    (hn : (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceC p m x ξ ^ 2 = 1) {g : ℂ → ℂ}
    (hg : IsInceCosPoly p g ∧ IsInceSolution ξ (inceA p m ξ) p g ∧
      (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, g x ^ 2 = 1 ∧ 0 < (g 0).re) (z : ℂ) :
    inceC p m z ξ = g z := by
  by_cases h : ∃! f : ℂ → ℂ, IsInceCosPoly p f ∧ IsInceSolution ξ (inceA p m ξ) p f ∧
      (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, f x ^ 2 = 1 ∧ 0 < (f 0).re
  · rw [inceC_def]; split_ifs
    exact congrFun (h.unique h.choose_spec.1 hg) z
  · have h0 : ∀ x, inceC p m x ξ = 0 := fun x => by rw [inceC_def]; split_ifs; rfl
    simp [h0] at hn

/-- `S_p^m(·, ξ)` is the only function with the defining properties of `inceS`, once
`S_p^m(·, ξ)` itself satisfies the normalization 28.31.12. -/
private lemma inceS_eq_of {p m : ℕ} {ξ : ℝ}
    (hn : (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceS p m x ξ ^ 2 = 1) {g : ℂ → ℂ}
    (hg : IsInceSinPoly p g ∧ IsInceSolution ξ (inceB p m ξ) p g ∧
      (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, g x ^ 2 = 1 ∧ 0 < (deriv g 0).re)
    (z : ℂ) : inceS p m z ξ = g z := by
  by_cases h : ∃! f : ℂ → ℂ, IsInceSinPoly p f ∧ IsInceSolution ξ (inceB p m ξ) p f ∧
      (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, f x ^ 2 = 1 ∧ 0 < (deriv f 0).re
  · rw [inceS_def]; split_ifs
    exact congrFun (h.unique h.choose_spec.1 hg) z
  · have h0 : ∀ x, inceS p m x ξ = 0 := fun x => by rw [inceS_def]; split_ifs; rfl
    simp [h0] at hn


/-! ### The Ince polynomials at `-ξ` -/

/-- `(-1)^p = 1` for even `p`. -/
private lemma neg_one_pow_of_even {p : ℕ} (hp : p % 2 = 0) : (-1 : ℂ) ^ p = 1 := by
  rw [neg_one_pow_eq_pow_mod_two, hp, pow_zero]

/-- `(-1)^p = -1` for odd `p`. -/
private lemma neg_one_pow_of_odd {p : ℕ} (hp : p % 2 = 1) : (-1 : ℂ) ^ p = -1 := by
  rw [neg_one_pow_eq_pow_mod_two, hp, pow_one]

/-- The derivative of `(-1)^k f(½π - z)` at `0` is `-(-1)^k f'(½π)`. -/
private lemma deriv_neg_one_pow_mul_comp_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) (k : ℕ) :
    deriv (fun z => (-1) ^ k * f (Real.pi / 2 - z)) 0 = -((-1) ^ k * deriv f ↑(Real.pi / 2)) := by
  have h1 : HasDerivAt (fun z => (-1 : ℂ) ^ k * f (Real.pi / 2 - z))
      ((-1) ^ k * (deriv f (Real.pi / 2 - 0) * (-1))) 0 :=
    ((hf _).hasDerivAt.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_sub _)).const_mul _
  rw [h1.deriv, sub_zero]
  push_cast; ring

/-- `C_p^{2k}(z, -ξ) = (-1)^k C_p^{2k}(½π - z, ξ)` for even `p`. -/
private lemma inceC_neg_of_even {p k : ℕ} (hp : p % 2 = 0) {ξ : ℝ}
    (hz : zerosIco (fun z => inceC p (2 * k) z ξ) = 2 * k)
    (hs : ∀ x : ℝ, x ∈ Ico 0 Real.pi → inceC p (2 * k) x ξ = 0 →
      deriv (fun z => inceC p (2 * k) z ξ) x ≠ 0)
    (hpos : 0 < (inceC p (2 * k) 0 ξ).re)
    (hn : (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceC p (2 * k) x ξ ^ 2 = 1)
    (hn' : (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceC p (2 * k) x (-ξ) ^ 2 = 1)
    (z : ℂ) : inceC p (2 * k) z (-ξ) = (-1) ^ k * inceC p (2 * k) (Real.pi / 2 - z) ξ := by
  have hCp := isInceCosPoly_inceC p (2 * k) ξ
  have hCs := isInceSolution_inceC p (2 * k) ξ
  have h0 : inceC p (2 * k) 0 ξ ≠ 0 := fun h => by simp [h] at hpos
  refine inceC_eq_of hn' ⟨(hCp.comp_pi_div_two_sub_of_even hp).neg_one_pow_mul k, ?_, ?_, ?_⟩ z
  · rw [inceA_neg_of_even hp]; push_cast; exact hCs.comp_pi_div_two_sub.const_mul _
  · have hI := integral_sq_comp_pi_div_two_sub hCp.periodic (neg_one_pow_sq k)
    beta_reduce at hI ⊢
    rw [hI]; exact hn
  · have h := sign_at_pi_div_two_of_ne hCs.1 hCp.ofReal_re hs
      (fun x => by push_cast; rw [hCp.pi_sub', neg_one_pow_of_even hp, one_mul])
      (eventually_re_pos_of_re_pos hCs.1 hpos) (k := k) (by simp [hz, h0])
    push_cast at h
    rwa [sub_zero, re_neg_one_pow_mul]

/-- `C_p^{2k+1}(z, -ξ) = (-1)^k S_p^{2k+1}(½π - z, ξ)` for odd `p`. -/
private lemma inceC_neg_of_odd {p k : ℕ} (hp : p % 2 = 1) {ξ : ℝ}
    (hz : zerosIco (fun z => inceS p (2 * k + 1) z ξ) = 2 * k + 1)
    (hs : ∀ x : ℝ, x ∈ Ico 0 Real.pi → inceS p (2 * k + 1) x ξ = 0 →
      deriv (fun z => inceS p (2 * k + 1) z ξ) x ≠ 0)
    (hpos : 0 < (deriv (fun z => inceS p (2 * k + 1) z ξ) 0).re)
    (hn : (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceS p (2 * k + 1) x ξ ^ 2 = 1)
    (hn' : (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceC p (2 * k + 1) x (-ξ) ^ 2 = 1)
    (z : ℂ) :
    inceC p (2 * k + 1) z (-ξ) = (-1) ^ k * inceS p (2 * k + 1) (Real.pi / 2 - z) ξ := by
  have hSp := isInceSinPoly_inceS p (2 * k + 1) ξ
  have hSs := isInceSolution_inceS p (2 * k + 1) ξ
  have h0 : inceS p (2 * k + 1) 0 ξ = 0 := by
    have := hSp.neg_eq 0; rw [neg_zero] at this; linear_combination this / 2
  refine inceC_eq_of hn' ⟨(hSp.comp_pi_div_two_sub_of_odd hp).neg_one_pow_mul k, ?_, ?_, ?_⟩ z
  · rw [(inceA_inceB_neg_of_odd hp _ _).1]; push_cast
    exact hSs.comp_pi_div_two_sub.const_mul _
  · have hI := integral_sq_comp_pi_div_two_sub hSp.periodic (neg_one_pow_sq k)
    beta_reduce at hI ⊢
    rw [hI]; exact hn
  · have h := sign_at_pi_div_two_of_ne hSs.1 hSp.ofReal_re hs
      (fun x => by push_cast; rw [hSp.pi_sub', neg_one_pow_of_odd hp, neg_neg, one_mul])
      (eventually_re_pos_of_deriv_pos hSs.1 hSp.ofReal_re h0 hpos) (k := k) (by simp [hz, h0])
    push_cast at h
    rwa [sub_zero, re_neg_one_pow_mul]

/-- `S_p^{2k+1}(z, -ξ) = (-1)^k C_p^{2k+1}(½π - z, ξ)` for odd `p`. -/
private lemma inceS_neg_of_odd {p k : ℕ} (hp : p % 2 = 1) {ξ : ℝ}
    (hz : zerosIco (fun z => inceC p (2 * k + 1) z ξ) = 2 * k + 1)
    (hs : ∀ x : ℝ, x ∈ Ico 0 Real.pi → inceC p (2 * k + 1) x ξ = 0 →
      deriv (fun z => inceC p (2 * k + 1) z ξ) x ≠ 0)
    (hpos : 0 < (inceC p (2 * k + 1) 0 ξ).re)
    (hn : (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceC p (2 * k + 1) x ξ ^ 2 = 1)
    (hn' : (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceS p (2 * k + 1) x (-ξ) ^ 2 = 1)
    (z : ℂ) :
    inceS p (2 * k + 1) z (-ξ) = (-1) ^ k * inceC p (2 * k + 1) (Real.pi / 2 - z) ξ := by
  have hCp := isInceCosPoly_inceC p (2 * k + 1) ξ
  have hCs := isInceSolution_inceC p (2 * k + 1) ξ
  have h0 : inceC p (2 * k + 1) 0 ξ ≠ 0 := fun h => by simp [h] at hpos
  have hsym : ∀ x : ℝ, inceC p (2 * k + 1) ↑(Real.pi - x) ξ = 0 ↔ inceC p (2 * k + 1) x ξ = 0 :=
    fun x => by push_cast; rw [hCp.pi_sub', neg_one_pow_of_odd hp]; simp
  have hπ2 : inceC p (2 * k + 1) ↑(Real.pi / 2) ξ = 0 := by
    have := hCp.pi_sub' (Real.pi / 2)
    rw [neg_one_pow_of_odd hp, show (Real.pi : ℂ) - Real.pi / 2 = Real.pi / 2 by ring] at this
    push_cast; linear_combination this / 2
  refine inceS_eq_of hn' ⟨(hCp.comp_pi_div_two_sub_of_odd hp).neg_one_pow_mul k, ?_, ?_, ?_⟩ z
  · rw [(inceA_inceB_neg_of_odd hp _ _).2]; push_cast
    exact hCs.comp_pi_div_two_sub.const_mul _
  · have hI := integral_sq_comp_pi_div_two_sub hCp.periodic (neg_one_pow_sq k)
    beta_reduce at hI ⊢
    rw [hI]; exact hn
  · have h := sign_deriv_at_pi_div_two hCs.1 hCp.ofReal_re hs hsym
      (eventually_re_pos_of_re_pos hCs.1 hpos) hπ2 (k := k) (by simp [hz, h0])
    rw [deriv_neg_one_pow_mul_comp_zero hCs.1, neg_re, re_neg_one_pow_mul]
    linarith

/-- `S_p^{2k+2}(z, -ξ) = (-1)^k S_p^{2k+2}(½π - z, ξ)` for even `p`. -/
private lemma inceS_neg_of_even {p k : ℕ} (hp : p % 2 = 0) {ξ : ℝ}
    (hz : zerosIco (fun z => inceS p (2 * k + 2) z ξ) = 2 * k + 2)
    (hs : ∀ x : ℝ, x ∈ Ico 0 Real.pi → inceS p (2 * k + 2) x ξ = 0 →
      deriv (fun z => inceS p (2 * k + 2) z ξ) x ≠ 0)
    (hpos : 0 < (deriv (fun z => inceS p (2 * k + 2) z ξ) 0).re)
    (hn : (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceS p (2 * k + 2) x ξ ^ 2 = 1)
    (hn' : (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceS p (2 * k + 2) x (-ξ) ^ 2 = 1)
    (z : ℂ) :
    inceS p (2 * k + 2) z (-ξ) = (-1) ^ k * inceS p (2 * k + 2) (Real.pi / 2 - z) ξ := by
  have hSp := isInceSinPoly_inceS p (2 * k + 2) ξ
  have hSs := isInceSolution_inceS p (2 * k + 2) ξ
  have h0 : inceS p (2 * k + 2) 0 ξ = 0 := by
    have := hSp.neg_eq 0; rw [neg_zero] at this; linear_combination this / 2
  have hsym : ∀ x : ℝ, inceS p (2 * k + 2) ↑(Real.pi - x) ξ = 0 ↔ inceS p (2 * k + 2) x ξ = 0 :=
    fun x => by push_cast; rw [hSp.pi_sub', neg_one_pow_of_even hp]; simp
  have hπ2 : inceS p (2 * k + 2) ↑(Real.pi / 2) ξ = 0 := by
    have := hSp.pi_sub' (Real.pi / 2)
    rw [neg_one_pow_of_even hp, show (Real.pi : ℂ) - Real.pi / 2 = Real.pi / 2 by ring] at this
    push_cast; linear_combination this / 2
  refine inceS_eq_of hn' ⟨(hSp.comp_pi_div_two_sub_of_even hp).neg_one_pow_mul k, ?_, ?_, ?_⟩ z
  · rw [inceB_neg_of_even hp]; push_cast
    exact hSs.comp_pi_div_two_sub.const_mul _
  · have hI := integral_sq_comp_pi_div_two_sub hSp.periodic (neg_one_pow_sq k)
    beta_reduce at hI ⊢
    rw [hI]; exact hn
  · have h := sign_deriv_at_pi_div_two hSs.1 hSp.ofReal_re hs hsym
      (eventually_re_pos_of_deriv_pos hSs.1 hSp.ofReal_re h0 hpos) hπ2 (k := k)
      (by simp [hz, h0])
    rw [deriv_neg_one_pow_mul_comp_zero hSs.1, neg_re, re_neg_one_pow_mul]
    linarith

/-! ### Change of sign of `ξ` (DLMF 28.31.19–28.31.20) -/

/-- `exp(-¼(-ξ) cos 2z) = exp(-¼ξ cos(2(½π - z)))`. -/
private lemma exp_neg_xi_cos_two_mul (ξ : ℝ) (z : ℂ) :
    Complex.exp (-(((-ξ : ℝ) : ℂ) * Complex.cos (2 * z)) / 4) =
      Complex.exp (-(ξ * Complex.cos (2 * (Real.pi / 2 - z))) / 4) := by
  rw [show 2 * ((Real.pi : ℂ) / 2 - z) = Real.pi - 2 * z by ring, Complex.cos_pi_sub]
  push_cast; ring_nf

/-- **Change of sign of `ξ`** (DLMF 28.31.19), from the characterization of the Ince
polynomials (DLMF §28.31(ii)): `hc_{2n}^{2m}(z, -ξ) = (-1)^m hc_{2n}^{2m}(½π - z, ξ)` and
`hc_{2n+1}^{2m+1}(z, -ξ) = (-1)^m hs_{2n+1}^{2m+1}(½π - z, ξ)`, `m ≤ n`. The hypotheses `hC`,
`hS` are the statements of `inceC_spec` and `inceS_spec`. -/
theorem paraboloidalHc_neg_xi_of_spec
    (hC : ∀ {p m : ℕ}, m ≤ p → m % 2 = p % 2 → ∀ ξ : ℝ,
        IsInceCosPoly p (fun z => inceC p m z ξ) ∧
          IsInceSolution ξ (inceA p m ξ) p (fun z => inceC p m z ξ) ∧
          zerosIco (fun z => inceC p m z ξ) = m ∧
          (∀ x : ℝ, x ∈ Ico 0 Real.pi → inceC p m x ξ = 0 → deriv (fun z => inceC p m z ξ) x ≠ 0) ∧
          (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceC p m x ξ ^ 2 = 1 ∧
          0 < (inceC p m 0 ξ).re ∧
          (∀ m' : ℕ, m' ≤ p → m' % 2 = p % 2 → m' ≠ m → inceA p m' ξ ≠ inceA p m ξ) ∧
          (∀ η : ℂ, (∃ f, IsInceCosPoly p f ∧ (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η p f) →
            ∃ m' : ℕ, m' ≤ p ∧ m' % 2 = p % 2 ∧ η = inceA p m' ξ))
    (hS : ∀ {p m : ℕ}, 1 ≤ m → m ≤ p → m % 2 = p % 2 → ∀ ξ : ℝ,
        IsInceSinPoly p (fun z => inceS p m z ξ) ∧
          IsInceSolution ξ (inceB p m ξ) p (fun z => inceS p m z ξ) ∧
          zerosIco (fun z => inceS p m z ξ) = m ∧
          (∀ x : ℝ, x ∈ Ico 0 Real.pi → inceS p m x ξ = 0 → deriv (fun z => inceS p m z ξ) x ≠ 0) ∧
          (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceS p m x ξ ^ 2 = 1 ∧
          0 < (deriv (fun z => inceS p m z ξ) 0).re ∧
          (∀ m' : ℕ, 1 ≤ m' → m' ≤ p → m' % 2 = p % 2 → m' ≠ m → inceB p m' ξ ≠ inceB p m ξ) ∧
          (∀ η : ℂ, (∃ f, IsInceSinPoly p f ∧ (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η p f) →
            ∃ m' : ℕ, 1 ≤ m' ∧ m' ≤ p ∧ m' % 2 = p % 2 ∧ η = inceB p m' ξ))
    {n m : ℕ} (hm : m ≤ n) (z : ℂ) (ξ : ℝ) :
    paraboloidalHc (2 * n) (2 * m) z (-ξ) =
        (-1) ^ m * paraboloidalHc (2 * n) (2 * m) (Real.pi / 2 - z) ξ ∧
      paraboloidalHc (2 * n + 1) (2 * m + 1) z (-ξ) =
        (-1) ^ m * paraboloidalHs (2 * n + 1) (2 * m + 1) (Real.pi / 2 - z) ξ := by
  have h₁ := hC (p := 2 * n) (m := 2 * m) (by omega) (by omega) ξ
  have h₁' := hC (p := 2 * n) (m := 2 * m) (by omega) (by omega) (-ξ)
  have h₂ := hS (p := 2 * n + 1) (m := 2 * m + 1) (by omega) (by omega) (by omega) ξ
  have h₂' := hC (p := 2 * n + 1) (m := 2 * m + 1) (by omega) (by omega) (-ξ)
  constructor
  · rw [paraboloidalHc_def, paraboloidalHc_def, inceC_neg_of_even (by omega) h₁.2.2.1
      h₁.2.2.2.1 h₁.2.2.2.2.2.1 h₁.2.2.2.2.1 h₁'.2.2.2.2.1, exp_neg_xi_cos_two_mul]
    ring
  · rw [paraboloidalHc_def, paraboloidalHs_def, inceC_neg_of_odd (by omega) h₂.2.2.1
      h₂.2.2.2.1 h₂.2.2.2.2.2.1 h₂.2.2.2.2.1 h₂'.2.2.2.2.1, exp_neg_xi_cos_two_mul]
    ring

/-- **Change of sign of `ξ`** (DLMF 28.31.20), from the characterization of the Ince
polynomials (DLMF §28.31(ii)): `hs_{2n+1}^{2m+1}(z, -ξ) = (-1)^m hc_{2n+1}^{2m+1}(½π - z, ξ)` and
`hs_{2n+2}^{2m+2}(z, -ξ) = (-1)^m hs_{2n+2}^{2m+2}(½π - z, ξ)`, `m ≤ n`. The hypotheses `hC`,
`hS` are the statements of `inceC_spec` and `inceS_spec`. -/
theorem paraboloidalHs_neg_xi_of_spec
    (hC : ∀ {p m : ℕ}, m ≤ p → m % 2 = p % 2 → ∀ ξ : ℝ,
        IsInceCosPoly p (fun z => inceC p m z ξ) ∧
          IsInceSolution ξ (inceA p m ξ) p (fun z => inceC p m z ξ) ∧
          zerosIco (fun z => inceC p m z ξ) = m ∧
          (∀ x : ℝ, x ∈ Ico 0 Real.pi → inceC p m x ξ = 0 → deriv (fun z => inceC p m z ξ) x ≠ 0) ∧
          (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceC p m x ξ ^ 2 = 1 ∧
          0 < (inceC p m 0 ξ).re ∧
          (∀ m' : ℕ, m' ≤ p → m' % 2 = p % 2 → m' ≠ m → inceA p m' ξ ≠ inceA p m ξ) ∧
          (∀ η : ℂ, (∃ f, IsInceCosPoly p f ∧ (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η p f) →
            ∃ m' : ℕ, m' ≤ p ∧ m' % 2 = p % 2 ∧ η = inceA p m' ξ))
    (hS : ∀ {p m : ℕ}, 1 ≤ m → m ≤ p → m % 2 = p % 2 → ∀ ξ : ℝ,
        IsInceSinPoly p (fun z => inceS p m z ξ) ∧
          IsInceSolution ξ (inceB p m ξ) p (fun z => inceS p m z ξ) ∧
          zerosIco (fun z => inceS p m z ξ) = m ∧
          (∀ x : ℝ, x ∈ Ico 0 Real.pi → inceS p m x ξ = 0 → deriv (fun z => inceS p m z ξ) x ≠ 0) ∧
          (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceS p m x ξ ^ 2 = 1 ∧
          0 < (deriv (fun z => inceS p m z ξ) 0).re ∧
          (∀ m' : ℕ, 1 ≤ m' → m' ≤ p → m' % 2 = p % 2 → m' ≠ m → inceB p m' ξ ≠ inceB p m ξ) ∧
          (∀ η : ℂ, (∃ f, IsInceSinPoly p f ∧ (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η p f) →
            ∃ m' : ℕ, 1 ≤ m' ∧ m' ≤ p ∧ m' % 2 = p % 2 ∧ η = inceB p m' ξ))
    {n m : ℕ} (hm : m ≤ n) (z : ℂ) (ξ : ℝ) :
    paraboloidalHs (2 * n + 1) (2 * m + 1) z (-ξ) =
        (-1) ^ m * paraboloidalHc (2 * n + 1) (2 * m + 1) (Real.pi / 2 - z) ξ ∧
      paraboloidalHs (2 * n + 2) (2 * m + 2) z (-ξ) =
        (-1) ^ m * paraboloidalHs (2 * n + 2) (2 * m + 2) (Real.pi / 2 - z) ξ := by
  have h₁ := hC (p := 2 * n + 1) (m := 2 * m + 1) (by omega) (by omega) ξ
  have h₁' := hS (p := 2 * n + 1) (m := 2 * m + 1) (by omega) (by omega) (by omega) (-ξ)
  have h₂ := hS (p := 2 * n + 2) (m := 2 * m + 2) (by omega) (by omega) (by omega) ξ
  have h₂' := hS (p := 2 * n + 2) (m := 2 * m + 2) (by omega) (by omega) (by omega) (-ξ)
  constructor
  · rw [paraboloidalHs_def, paraboloidalHc_def, inceS_neg_of_odd (by omega) h₁.2.2.1
      h₁.2.2.2.1 h₁.2.2.2.2.2.1 h₁.2.2.2.2.1 h₁'.2.2.2.2.1, exp_neg_xi_cos_two_mul]
    ring
  · rw [paraboloidalHs_def, paraboloidalHs_def, inceS_neg_of_even (by omega) h₂.2.2.1
      h₂.2.2.2.1 h₂.2.2.2.2.2.1 h₂.2.2.2.2.1 h₂'.2.2.2.2.1, exp_neg_xi_cos_two_mul]
    ring


/-! ### Solutions of the Whittaker–Hill equation -/

/-- A solution of the Whittaker–Hill equation 28.31.1 with zero Cauchy data at `0` vanishes. -/
private lemma IsWhittakerHillSolution.eq_zero {A B k c : ℂ} {W : ℂ → ℂ}
    (hW : IsWhittakerHillSolution A B k c W) (h0 : W 0 = 0) (h1 : deriv W 0 = 0) : W = 0 := by
  have hode : ∀ᶠ w in 𝓝 (0 : ℂ), deriv (deriv W) w = (fun _ => (0 : ℂ)) w * deriv W w +
      (fun z => -(A + B * Complex.cos (2 * z) - (k * c) ^ 2 / 2 * Complex.cos (4 * z))) w *
        W w :=
    Eventually.of_forall fun w => by rw [(hW.2 w).deriv]; ring
  have hcos : ∀ a : ℂ, Differentiable ℂ (fun z => Complex.cos (a * z)) := fun a =>
    Complex.differentiable_cos.comp (differentiable_id.const_mul a)
  have hq : Differentiable ℂ
      (fun z => -(A + B * Complex.cos (2 * z) - (k * c) ^ 2 / 2 * Complex.cos (4 * z))) :=
    (((differentiable_const A).add ((differentiable_const B).mul (hcos 2))).sub
      ((differentiable_const _).mul (hcos 4))).neg
  have hgerm := (Differentiable.analyticAt hW.1 0).eventuallyEq_zero_of_deriv_deriv_eq
    analyticAt_const (hq.analyticAt 0) hode h0 h1
  have han : AnalyticOnNhd ℂ W univ := fun z _ => Differentiable.analyticAt hW.1 z
  funext z
  exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ 0)
    hgerm (mem_univ z)

/-- Linear combinations of solutions of the Whittaker–Hill equation are solutions. -/
private lemma IsWhittakerHillSolution.linear_comb {A B k c : ℂ} {W U : ℂ → ℂ}
    (hW : IsWhittakerHillSolution A B k c W) (hU : IsWhittakerHillSolution A B k c U) (a b : ℂ) :
    IsWhittakerHillSolution A B k c (fun z => a * W z + b * U z) := by
  have hd : deriv (fun z => a * W z + b * U z) = fun z => a * deriv W z + b * deriv U z :=
    funext fun z => (((hW.1 z).hasDerivAt.const_mul a).add
      ((hU.1 z).hasDerivAt.const_mul b)).deriv
  refine ⟨((differentiable_const a).mul hW.1).add ((differentiable_const b).mul hU.1),
    fun z => ?_⟩
  rw [hd]
  exact (((hW.2 z).const_mul a).add ((hU.2 z).const_mul b)).congr_deriv (by ring)

/-- Translation by `π` maps solutions of 28.31.1 to solutions. -/
private lemma IsWhittakerHillSolution.comp_add_pi {A B k c : ℂ} {W : ℂ → ℂ}
    (hW : IsWhittakerHillSolution A B k c W) :
    IsWhittakerHillSolution A B k c (fun z => W (z + Real.pi)) := by
  have hd : deriv (fun z => W (z + Real.pi)) = fun z => deriv W (z + Real.pi) :=
    funext fun z => deriv_comp_add_const _ _ _
  refine ⟨hW.1.comp (differentiable_id.add_const _), fun z => ?_⟩
  rw [hd]
  have h := (hW.2 (z + Real.pi)).comp z ((hasDerivAt_id z).add_const (Real.pi : ℂ))
  refine h.congr_deriv ?_
  have h2 : Complex.cos (2 * (z + Real.pi)) = Complex.cos (2 * z) := by
    rw [show 2 * (z + (Real.pi : ℂ)) = 2 * z + (1 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Complex.cos_add_nat_mul_two_pi]
  have h4 : Complex.cos (4 * (z + Real.pi)) = Complex.cos (4 * z) := by
    rw [show 4 * (z + (Real.pi : ℂ)) = 4 * z + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Complex.cos_add_nat_mul_two_pi]
  simp only [h2, h4, mul_one]

/-- Reflection in `¼π` maps solutions of 28.31.1 with `B` to solutions with `-B`. -/
private lemma IsWhittakerHillSolution.comp_pi_div_two_sub {A B k c : ℂ} {W : ℂ → ℂ}
    (hW : IsWhittakerHillSolution A B k c W) :
    IsWhittakerHillSolution A (-B) k c (fun z => W (Real.pi / 2 - z)) := by
  have hd : deriv (fun z => W (Real.pi / 2 - z)) = fun z => -deriv W (Real.pi / 2 - z) :=
    funext fun z => deriv_comp_const_sub _ _ _
  refine ⟨hW.1.comp (differentiable_const _ |>.sub differentiable_id), fun z => ?_⟩
  rw [hd]
  have h := ((hW.2 (Real.pi / 2 - z)).comp z ((hasDerivAt_id z).const_sub _)).neg
  refine h.congr_deriv ?_
  have h2 : Complex.cos (2 * (Real.pi / 2 - z)) = -Complex.cos (2 * z) := by
    rw [show 2 * ((Real.pi : ℂ) / 2 - z) = Real.pi - 2 * z by ring, Complex.cos_pi_sub]
  have h4 : Complex.cos (4 * (Real.pi / 2 - z)) = Complex.cos (4 * z) := by
    rw [show 4 * ((Real.pi : ℂ) / 2 - z) = -(4 * z) + (1 : ℕ) * (2 * Real.pi) by
      push_cast; ring, Complex.cos_add_nat_mul_two_pi, Complex.cos_neg]
  rw [h2, h4]
  ring

/-- The derivative of an even function vanishes at `0`. -/
private lemma deriv_zero_of_even {W : ℂ → ℂ} (hW : ∀ z, W (-z) = W z) : deriv W 0 = 0 := by
  have h := deriv_comp_neg (f := W) (x := 0)
  rw [show (fun x => W (-x)) = W from funext hW, neg_zero] at h
  linear_combination h / 2

/-- Two solutions of 28.31.1 with vanishing Wronskian at `0` are proportional, when the first
has nonzero Cauchy data. -/
private lemma IsWhittakerHillSolution.exists_eq_mul {A B k c : ℂ} {W U : ℂ → ℂ}
    (hW : IsWhittakerHillSolution A B k c W) (hU : IsWhittakerHillSolution A B k c U)
    (hwr : W 0 * deriv U 0 - U 0 * deriv W 0 = 0) (hne : W 0 ≠ 0 ∨ deriv W 0 ≠ 0) :
    ∃ s : ℂ, ∀ z, U z = s * W z := by
  have key : ∀ s : ℂ, U 0 - s * W 0 = 0 → deriv U 0 - s * deriv W 0 = 0 →
      ∀ z, U z = s * W z := fun s h0 h1 z => by
    have hD := hU.linear_comb hW 1 (-s)
    have hh : HasDerivAt (fun z => 1 * U z + -s * W z) (1 * deriv U 0 + -s * deriv W 0) 0 :=
      ((hU.1 0).hasDerivAt.const_mul 1).add ((hW.1 0).hasDerivAt.const_mul (-s))
    have := congrFun (hD.eq_zero (by linear_combination h0)
      (by rw [hh.deriv]; linear_combination h1)) z
    simp only [Pi.zero_apply] at this
    linear_combination this
  rcases hne with h | h
  · have hinv := inv_mul_cancel₀ h
    exact ⟨U 0 / W 0, key _ (by linear_combination -(U 0) * hinv)
      (by linear_combination (W 0)⁻¹ * hwr - deriv U 0 * hinv)⟩
  · have hinv := inv_mul_cancel₀ h
    exact ⟨deriv U 0 / deriv W 0, key _
      (by linear_combination -(deriv W 0)⁻¹ * hwr - U 0 * hinv)
      (by linear_combination -(deriv U 0) * hinv)⟩

/-- **Parity about `½π`.** A nonzero `2π`-periodic solution of 28.31.1 that is even or odd
satisfies `W(z + π) = s W(z)` with `s = ±1`. -/
private lemma IsWhittakerHillSolution.add_pi_eq {A B k c : ℂ} {W : ℂ → ℂ}
    (hW : IsWhittakerHillSolution A B k c W) (hper : Function.Periodic W (2 * Real.pi))
    (hne : W ≠ 0) (hpar : (∀ z, W (-z) = W z) ∨ (∀ z, W (-z) = -W z)) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ ∀ z, W (z + Real.pi) = s * W z := by
  have hU := hW.comp_add_pi
  have hshift : ∀ z, W (z - Real.pi) = W (z + Real.pi) := fun z => by
    rw [← hper (z - Real.pi)]; congr 1; ring
  have hcd : W 0 ≠ 0 ∨ deriv W 0 ≠ 0 := by
    by_contra h; push Not at h; exact hne (hW.eq_zero h.1 h.2)
  obtain ⟨s, hs⟩ : ∃ s : ℂ, ∀ z, W (z + Real.pi) = s * W z := by
    refine hW.exists_eq_mul hU ?_ hcd
    rcases hpar with he | ho
    · have hUe : ∀ z, W (-z + Real.pi) = W (z + Real.pi) := fun z => by
        rw [show -z + (Real.pi : ℂ) = -(z - Real.pi) by ring, he, hshift]
      rw [deriv_zero_of_even he, deriv_zero_of_even (W := fun z => W (z + Real.pi)) hUe]
      ring
    · have h0 : ∀ {V : ℂ → ℂ}, (∀ z, V (-z) = -V z) → V 0 = 0 := fun {V} hV => by
        have := hV 0; rw [neg_zero] at this; linear_combination this / 2
      have hUo : ∀ z, W (-z + Real.pi) = -W (z + Real.pi) := fun z => by
        rw [show -z + (Real.pi : ℂ) = -(z - Real.pi) by ring, ho, hshift]
      rw [h0 ho, h0 (V := fun z => W (z + Real.pi)) hUo]
      ring
  refine ⟨s, ?_, hs⟩
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, W z₀ ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  have h2 : s * s * W z₀ = W z₀ := by
    rw [mul_assoc, ← hs, ← hs, add_assoc, ← two_mul]; exact hper z₀
  have : s * s = 1 := mul_right_cancel₀ hz₀ (by rw [h2, one_mul])
  exact mul_self_eq_one_iff.mp this

/-! ### Admissible indices -/

/-- Outside the admissible indices, `C_p^{m'}(·, ξ)` is either `0` or equal to an admissible
`C_p^{m''}(·, ξ)`. -/
private lemma inceC_eq_zero_or_admissible
    (hC : ∀ {p m : ℕ}, m ≤ p → m % 2 = p % 2 → ∀ ξ : ℝ,
        IsInceCosPoly p (fun z => inceC p m z ξ) ∧
          IsInceSolution ξ (inceA p m ξ) p (fun z => inceC p m z ξ) ∧
          zerosIco (fun z => inceC p m z ξ) = m ∧
          (∀ x : ℝ, x ∈ Ico 0 Real.pi → inceC p m x ξ = 0 → deriv (fun z => inceC p m z ξ) x ≠ 0) ∧
          (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceC p m x ξ ^ 2 = 1 ∧
          0 < (inceC p m 0 ξ).re ∧
          (∀ m' : ℕ, m' ≤ p → m' % 2 = p % 2 → m' ≠ m → inceA p m' ξ ≠ inceA p m ξ) ∧
          (∀ η : ℂ, (∃ f, IsInceCosPoly p f ∧ (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η p f) →
            ∃ m' : ℕ, m' ≤ p ∧ m' % 2 = p % 2 ∧ η = inceA p m' ξ))
    (p m' : ℕ) (ξ : ℝ) :
    (∀ z, inceC p m' z ξ = 0) ∨
      ∃ m'' : ℕ, m'' ≤ p ∧ m'' % 2 = p % 2 ∧ ∀ z, inceC p m' z ξ = inceC p m'' z ξ := by
  by_cases h : ∃! f : ℂ → ℂ, IsInceCosPoly p f ∧ IsInceSolution ξ (inceA p m' ξ) p f ∧
      (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, f x ^ 2 = 1 ∧ 0 < (f 0).re
  · right
    obtain ⟨hf1, hf2, hf3, hf4⟩ := h.choose_spec.1
    have hf0 : h.choose 0 ≠ 0 := fun h0 => by simp [h0] at hf4
    obtain ⟨m'', hm'', hpm'', hη⟩ := (hC le_rfl rfl ξ).2.2.2.2.2.2.2 _ ⟨_, hf1, ⟨0, hf0⟩, hf2⟩
    refine ⟨m'', hm'', hpm'', fun z => ?_⟩
    rw [inceC_eq_of (hC hm'' hpm'' ξ).2.2.2.2.1 ⟨hf1, hη ▸ hf2, hf3, hf4⟩ z, inceC_def]
    split_ifs
    rfl
  · left
    intro z
    rw [inceC_def]
    split_ifs
    rfl

/-- Outside the admissible indices, `S_p^{m'}(·, ξ)` is either `0` or equal to an admissible
`S_p^{m''}(·, ξ)`. -/
private lemma inceS_eq_zero_or_admissible
    (hS : ∀ {p m : ℕ}, 1 ≤ m → m ≤ p → m % 2 = p % 2 → ∀ ξ : ℝ,
        IsInceSinPoly p (fun z => inceS p m z ξ) ∧
          IsInceSolution ξ (inceB p m ξ) p (fun z => inceS p m z ξ) ∧
          zerosIco (fun z => inceS p m z ξ) = m ∧
          (∀ x : ℝ, x ∈ Ico 0 Real.pi → inceS p m x ξ = 0 → deriv (fun z => inceS p m z ξ) x ≠ 0) ∧
          (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceS p m x ξ ^ 2 = 1 ∧
          0 < (deriv (fun z => inceS p m z ξ) 0).re ∧
          (∀ m' : ℕ, 1 ≤ m' → m' ≤ p → m' % 2 = p % 2 → m' ≠ m → inceB p m' ξ ≠ inceB p m ξ) ∧
          (∀ η : ℂ, (∃ f, IsInceSinPoly p f ∧ (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η p f) →
            ∃ m' : ℕ, 1 ≤ m' ∧ m' ≤ p ∧ m' % 2 = p % 2 ∧ η = inceB p m' ξ))
    (p m' : ℕ) (ξ : ℝ) :
    (∀ z, inceS p m' z ξ = 0) ∨
      ∃ m'' : ℕ, 1 ≤ m'' ∧ m'' ≤ p ∧ m'' % 2 = p % 2 ∧
        ∀ z, inceS p m' z ξ = inceS p m'' z ξ := by
  by_cases h : ∃! f : ℂ → ℂ, IsInceSinPoly p f ∧ IsInceSolution ξ (inceB p m' ξ) p f ∧
      (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, f x ^ 2 = 1 ∧ 0 < (deriv f 0).re
  · right
    obtain ⟨hf1, hf2, hf3, hf4⟩ := h.choose_spec.1
    have hp : 1 ≤ p := by
      by_contra hp0
      obtain ⟨B, hB⟩ := hf1
      have h0 : h.choose = fun _ => 0 := funext fun z => by
        rw [hB, show p = 0 by omega]; simp [inceFrequencies, Finset.filter_singleton]
      rw [h0, deriv_const] at hf4
      simp at hf4
    obtain ⟨z₀, hz₀⟩ : ∃ z₀, h.choose z₀ ≠ 0 := by
      by_contra h0; push Not at h0
      rw [show h.choose = fun _ => 0 from funext h0, deriv_const] at hf4
      simp at hf4
    obtain ⟨m'', hm1, hm'', hpm'', hη⟩ :=
      (hS hp le_rfl rfl ξ).2.2.2.2.2.2.2 _ ⟨_, hf1, ⟨z₀, hz₀⟩, hf2⟩
    refine ⟨m'', hm1, hm'', hpm'', fun z => ?_⟩
    rw [inceS_eq_of (hS hm1 hm'' hpm'' ξ).2.2.2.2.1 ⟨hf1, hη ▸ hf2, hf3, hf4⟩ z, inceS_def]
    split_ifs
    rfl
  · left
    intro z
    rw [inceS_def]
    split_ifs
    rfl

/-! ### Asymptotic behaviour for `-ξ` (§28.31(iii)) -/

/-- `hc_p^m(w, -ξ)` is a nonzero multiple of `hc_p^m(½π - w, ξ)` or of `hs_p^m(½π - w, ξ)`
(DLMF 28.31.19), for admissible `p, m`. -/
private lemma paraboloidalHc_neg_xi_eq
    (hC : ∀ {p m : ℕ}, m ≤ p → m % 2 = p % 2 → ∀ ξ : ℝ,
        IsInceCosPoly p (fun z => inceC p m z ξ) ∧
          IsInceSolution ξ (inceA p m ξ) p (fun z => inceC p m z ξ) ∧
          zerosIco (fun z => inceC p m z ξ) = m ∧
          (∀ x : ℝ, x ∈ Ico 0 Real.pi → inceC p m x ξ = 0 → deriv (fun z => inceC p m z ξ) x ≠ 0) ∧
          (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceC p m x ξ ^ 2 = 1 ∧
          0 < (inceC p m 0 ξ).re ∧
          (∀ m' : ℕ, m' ≤ p → m' % 2 = p % 2 → m' ≠ m → inceA p m' ξ ≠ inceA p m ξ) ∧
          (∀ η : ℂ, (∃ f, IsInceCosPoly p f ∧ (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η p f) →
            ∃ m' : ℕ, m' ≤ p ∧ m' % 2 = p % 2 ∧ η = inceA p m' ξ))
    (hS : ∀ {p m : ℕ}, 1 ≤ m → m ≤ p → m % 2 = p % 2 → ∀ ξ : ℝ,
        IsInceSinPoly p (fun z => inceS p m z ξ) ∧
          IsInceSolution ξ (inceB p m ξ) p (fun z => inceS p m z ξ) ∧
          zerosIco (fun z => inceS p m z ξ) = m ∧
          (∀ x : ℝ, x ∈ Ico 0 Real.pi → inceS p m x ξ = 0 → deriv (fun z => inceS p m z ξ) x ≠ 0) ∧
          (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceS p m x ξ ^ 2 = 1 ∧
          0 < (deriv (fun z => inceS p m z ξ) 0).re ∧
          (∀ m' : ℕ, 1 ≤ m' → m' ≤ p → m' % 2 = p % 2 → m' ≠ m → inceB p m' ξ ≠ inceB p m ξ) ∧
          (∀ η : ℂ, (∃ f, IsInceSinPoly p f ∧ (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η p f) →
            ∃ m' : ℕ, 1 ≤ m' ∧ m' ≤ p ∧ m' % 2 = p % 2 ∧ η = inceB p m' ξ))
    {p m : ℕ} (hm : m ≤ p) (hpm : m % 2 = p % 2) (ξ : ℝ) :
    ∃ σ : ℂ, σ ≠ 0 ∧
      ((∀ w, paraboloidalHc p m w (-ξ) = σ * paraboloidalHc p m (Real.pi / 2 - w) ξ) ∨
        (1 ≤ m ∧ ∀ w, paraboloidalHc p m w (-ξ) = σ * paraboloidalHs p m (Real.pi / 2 - w) ξ)) := by
  rcases Nat.mod_two_eq_zero_or_one p with hp | hp
  · obtain ⟨n, rfl⟩ : ∃ n, p = 2 * n := ⟨p / 2, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
    exact ⟨(-1) ^ k, by simp, Or.inl fun w =>
      (paraboloidalHc_neg_xi_of_spec hC hS (by omega) w ξ).1⟩
  · obtain ⟨n, rfl⟩ : ∃ n, p = 2 * n + 1 := ⟨p / 2, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    exact ⟨(-1) ^ k, by simp, Or.inr ⟨by omega, fun w =>
      (paraboloidalHc_neg_xi_of_spec hC hS (by omega) w ξ).2⟩⟩

/-- `hs_p^m(w, -ξ)` is a nonzero multiple of `hc_p^m(½π - w, ξ)` or of `hs_p^m(½π - w, ξ)`
(DLMF 28.31.20), for admissible `p, m`, `m ≥ 1`. -/
private lemma paraboloidalHs_neg_xi_eq
    (hC : ∀ {p m : ℕ}, m ≤ p → m % 2 = p % 2 → ∀ ξ : ℝ,
        IsInceCosPoly p (fun z => inceC p m z ξ) ∧
          IsInceSolution ξ (inceA p m ξ) p (fun z => inceC p m z ξ) ∧
          zerosIco (fun z => inceC p m z ξ) = m ∧
          (∀ x : ℝ, x ∈ Ico 0 Real.pi → inceC p m x ξ = 0 → deriv (fun z => inceC p m z ξ) x ≠ 0) ∧
          (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceC p m x ξ ^ 2 = 1 ∧
          0 < (inceC p m 0 ξ).re ∧
          (∀ m' : ℕ, m' ≤ p → m' % 2 = p % 2 → m' ≠ m → inceA p m' ξ ≠ inceA p m ξ) ∧
          (∀ η : ℂ, (∃ f, IsInceCosPoly p f ∧ (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η p f) →
            ∃ m' : ℕ, m' ≤ p ∧ m' % 2 = p % 2 ∧ η = inceA p m' ξ))
    (hS : ∀ {p m : ℕ}, 1 ≤ m → m ≤ p → m % 2 = p % 2 → ∀ ξ : ℝ,
        IsInceSinPoly p (fun z => inceS p m z ξ) ∧
          IsInceSolution ξ (inceB p m ξ) p (fun z => inceS p m z ξ) ∧
          zerosIco (fun z => inceS p m z ξ) = m ∧
          (∀ x : ℝ, x ∈ Ico 0 Real.pi → inceS p m x ξ = 0 → deriv (fun z => inceS p m z ξ) x ≠ 0) ∧
          (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceS p m x ξ ^ 2 = 1 ∧
          0 < (deriv (fun z => inceS p m z ξ) 0).re ∧
          (∀ m' : ℕ, 1 ≤ m' → m' ≤ p → m' % 2 = p % 2 → m' ≠ m → inceB p m' ξ ≠ inceB p m ξ) ∧
          (∀ η : ℂ, (∃ f, IsInceSinPoly p f ∧ (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η p f) →
            ∃ m' : ℕ, 1 ≤ m' ∧ m' ≤ p ∧ m' % 2 = p % 2 ∧ η = inceB p m' ξ))
    {p m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ p) (hpm : m % 2 = p % 2) (ξ : ℝ) :
    ∃ σ : ℂ, σ ≠ 0 ∧
      ((∀ w, paraboloidalHs p m w (-ξ) = σ * paraboloidalHc p m (Real.pi / 2 - w) ξ) ∨
        (∀ w, paraboloidalHs p m w (-ξ) = σ * paraboloidalHs p m (Real.pi / 2 - w) ξ)) := by
  rcases Nat.mod_two_eq_zero_or_one p with hp | hp
  · obtain ⟨n, rfl⟩ : ∃ n, p = 2 * n + 2 := ⟨p / 2 - 1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 2 := ⟨m / 2 - 1, by omega⟩
    exact ⟨(-1) ^ k, by simp, Or.inr fun w =>
      (paraboloidalHs_neg_xi_of_spec hC hS (by omega) w ξ).2⟩
  · obtain ⟨n, rfl⟩ : ∃ n, p = 2 * n + 1 := ⟨p / 2, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    exact ⟨(-1) ^ k, by simp, Or.inl fun w =>
      (paraboloidalHs_neg_xi_of_spec hC hS (by omega) w ξ).1⟩

/-- `cos(2(½π + w)) = -cos 2w` and `sin(½π + w) = cos w`. -/
private lemma cos_two_mul_sin_pi_div_two_add (w : ℂ) :
    Complex.cos (2 * (Real.pi / 2 + w)) = -Complex.cos (2 * w) ∧
      Complex.sin (Real.pi / 2 + w) = Complex.cos w := by
  refine ⟨?_, by rw [add_comm, Complex.sin_add_pi_div_two]⟩
  rw [show 2 * ((Real.pi : ℂ) / 2 + w) = 2 * w + Real.pi by ring, Complex.cos_add_pi]

/-- The comparison function of the first paragraph of §28.31(iii) at `-ξ` and `½π + iy`
equals the one at `ξ` and `iy`. -/
private lemma asymptotic_denominator_eq (ξ y : ℝ) (e : ℤ) :
    Complex.exp (ξ * Complex.cos (2 * (Real.pi / 2 + I * y)) / 4) *
        Complex.sin (Real.pi / 2 + I * y) ^ e =
      Complex.exp (-(ξ * Complex.cos (2 * (I * y))) / 4) * Complex.cos (I * y) ^ e ∧
    Complex.exp (-(ξ * Complex.cos (2 * (Real.pi / 2 + I * y))) / 4) *
        Complex.sin (Real.pi / 2 + I * y) ^ e =
      Complex.exp (ξ * Complex.cos (2 * (I * y)) / 4) * Complex.cos (I * y) ^ e := by
  obtain ⟨h1, h2⟩ := cos_two_mul_sin_pi_div_two_add (I * y)
  rw [h1, h2]
  constructor <;> congr 2 <;> ring

/-- Transfer of a limit of `G(iy)/D(y)` to `τ G(iy)/D(y)`. -/
private lemma tendsto_ratio_transfer {F G D D' : ℝ → ℂ} {l : Filter ℝ} {C τ : ℂ}
    (h : Tendsto (fun y => G y / D y) l (𝓝 C)) (hFG : ∀ y, F y = τ * G y) (hD : ∀ y, D' y = D y) :
    Tendsto (fun y => F y / D' y) l (𝓝 (τ * C)) :=
  (h.const_mul τ).congr fun y => by rw [hFG, hD, mul_div_assoc]

/-- **Asymptotic behaviour, `-ξ < 0`** (DLMF §28.31(iii), second paragraph, corrected form of
`paraboloidal_asymptotic_neg`), from the first paragraph (`hpos`, the statement of
`paraboloidal_asymptotic_pos`) and the reflection formulas 28.31.19–28.31.20. The hypotheses
`hC`, `hS` are the statements of `inceC_spec` and `inceS_spec`. -/
theorem paraboloidal_asymptotic_neg_of_spec
    (hC : ∀ {p m : ℕ}, m ≤ p → m % 2 = p % 2 → ∀ ξ : ℝ,
        IsInceCosPoly p (fun z => inceC p m z ξ) ∧
          IsInceSolution ξ (inceA p m ξ) p (fun z => inceC p m z ξ) ∧
          zerosIco (fun z => inceC p m z ξ) = m ∧
          (∀ x : ℝ, x ∈ Ico 0 Real.pi → inceC p m x ξ = 0 → deriv (fun z => inceC p m z ξ) x ≠ 0) ∧
          (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceC p m x ξ ^ 2 = 1 ∧
          0 < (inceC p m 0 ξ).re ∧
          (∀ m' : ℕ, m' ≤ p → m' % 2 = p % 2 → m' ≠ m → inceA p m' ξ ≠ inceA p m ξ) ∧
          (∀ η : ℂ, (∃ f, IsInceCosPoly p f ∧ (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η p f) →
            ∃ m' : ℕ, m' ≤ p ∧ m' % 2 = p % 2 ∧ η = inceA p m' ξ))
    (hS : ∀ {p m : ℕ}, 1 ≤ m → m ≤ p → m % 2 = p % 2 → ∀ ξ : ℝ,
        IsInceSinPoly p (fun z => inceS p m z ξ) ∧
          IsInceSolution ξ (inceB p m ξ) p (fun z => inceS p m z ξ) ∧
          zerosIco (fun z => inceS p m z ξ) = m ∧
          (∀ x : ℝ, x ∈ Ico 0 Real.pi → inceS p m x ξ = 0 → deriv (fun z => inceS p m z ξ) x ≠ 0) ∧
          (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceS p m x ξ ^ 2 = 1 ∧
          0 < (deriv (fun z => inceS p m z ξ) 0).re ∧
          (∀ m' : ℕ, 1 ≤ m' → m' ≤ p → m' % 2 = p % 2 → m' ≠ m → inceB p m' ξ ≠ inceB p m ξ) ∧
          (∀ η : ℂ, (∃ f, IsInceSinPoly p f ∧ (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η p f) →
            ∃ m' : ℕ, 1 ≤ m' ∧ m' ≤ p ∧ m' % 2 = p % 2 ∧ η = inceB p m' ξ))
    {ξ : ℝ} {p m : ℕ} (hm : m ≤ p) (hpm : m % 2 = p % 2)
    (hpos :
        (∀ F : ℂ → ℂ, (F = fun z => paraboloidalHc p m z ξ) ∨
            (1 ≤ m ∧ F = fun z => paraboloidalHs p m z ξ) →
          ∃ C₁ C₂ : ℂ, C₁ ≠ 0 ∧ C₂ ≠ 0 ∧
            Tendsto (fun y : ℝ => F (I * y) /
              (Complex.exp (-(ξ * Complex.cos (2 * (I * y))) / 4) * Complex.cos (I * y) ^ p))
              atTop (𝓝 C₁) ∧
            Tendsto (fun y : ℝ => F (I * y) /
              (Complex.exp (-(ξ * Complex.cos (2 * (I * y))) / 4) * Complex.cos (I * y) ^ p))
              atBot (𝓝 C₂)) ∧
        ∀ (η : ℂ) (W : ℂ → ℂ),
          IsWhittakerHillSolution (η - (ξ : ℂ) ^ 2 / 8) (-((p : ℂ) + 1) * ξ) (I * ξ / 2) 1 W →
          Function.Periodic W (2 * Real.pi) → (W ≠ 0) →
          ((∀ z, W (-z) = W z) ∨ (∀ z, W (-z) = -W z)) →
          (∀ (m' : ℕ) (c : ℂ), W ≠ fun z => c * paraboloidalHc p m' z ξ) →
          (∀ (m' : ℕ) (c : ℂ), W ≠ fun z => c * paraboloidalHs p m' z ξ) →
          ∃ C₁ C₂ : ℂ, C₁ ≠ 0 ∧ C₂ ≠ 0 ∧
            Tendsto (fun y : ℝ => W (I * y) /
              (Complex.exp (ξ * Complex.cos (2 * (I * y)) / 4) *
                Complex.cos (I * y) ^ (-(p : ℤ) - 2)))
              atTop (𝓝 C₁) ∧
            Tendsto (fun y : ℝ => W (I * y) /
              (Complex.exp (ξ * Complex.cos (2 * (I * y)) / 4) *
                Complex.cos (I * y) ^ (-(p : ℤ) - 2)))
              atBot (𝓝 C₂)) :
    (∀ F : ℂ → ℂ, (F = fun z => paraboloidalHc p m z (-ξ)) ∨
        (1 ≤ m ∧ F = fun z => paraboloidalHs p m z (-ξ)) →
      ∃ C₁ C₂ : ℂ, C₁ ≠ 0 ∧ C₂ ≠ 0 ∧
        Tendsto (fun y : ℝ => F (Real.pi / 2 + I * y) /
          (Complex.exp (ξ * Complex.cos (2 * (Real.pi / 2 + I * y)) / 4) *
            Complex.sin (Real.pi / 2 + I * y) ^ p)) atTop (𝓝 C₁) ∧
        Tendsto (fun y : ℝ => F (Real.pi / 2 + I * y) /
          (Complex.exp (ξ * Complex.cos (2 * (Real.pi / 2 + I * y)) / 4) *
            Complex.sin (Real.pi / 2 + I * y) ^ p)) atBot (𝓝 C₂)) ∧
    ∀ (η : ℂ) (W : ℂ → ℂ),
      IsWhittakerHillSolution (η - (ξ : ℂ) ^ 2 / 8) (((p : ℂ) + 1) * ξ) (I * ξ / 2) 1 W →
      Function.Periodic W (2 * Real.pi) → (W ≠ 0) →
      ((∀ z, W (-z) = W z) ∨ (∀ z, W (-z) = -W z)) →
      (∀ (m' : ℕ) (c : ℂ), W ≠ fun z => c * paraboloidalHc p m' z (-ξ)) →
      (∀ (m' : ℕ) (c : ℂ), W ≠ fun z => c * paraboloidalHs p m' z (-ξ)) →
      ∃ C₁ C₂ : ℂ, C₁ ≠ 0 ∧ C₂ ≠ 0 ∧
        Tendsto (fun y : ℝ => W (Real.pi / 2 + I * y) /
          (Complex.exp (-(ξ * Complex.cos (2 * (Real.pi / 2 + I * y))) / 4) *
            Complex.sin (Real.pi / 2 + I * y) ^ (-(p : ℤ) - 2))) atTop (𝓝 C₁) ∧
        Tendsto (fun y : ℝ => W (Real.pi / 2 + I * y) /
          (Complex.exp (-(ξ * Complex.cos (2 * (Real.pi / 2 + I * y))) / 4) *
            Complex.sin (Real.pi / 2 + I * y) ^ (-(p : ℤ) - 2))) atBot (𝓝 C₂) := by
  obtain ⟨hpos₁, hpos₂⟩ := hpos
  refine ⟨fun F hF => ?_, fun η W hW hper hne hpar hnc hns => ?_⟩
  · obtain ⟨G, hG, τ, hτ, hFG⟩ : ∃ G : ℂ → ℂ, ((G = fun z => paraboloidalHc p m z ξ) ∨
        (1 ≤ m ∧ G = fun z => paraboloidalHs p m z ξ)) ∧
        ∃ τ : ℂ, τ ≠ 0 ∧ ∀ y : ℝ, F (Real.pi / 2 + I * y) = τ * G (I * y) := by
      rcases hF with rfl | ⟨hm1, rfl⟩
      · obtain ⟨σ, hσ, h | ⟨hm1, h⟩⟩ := paraboloidalHc_neg_xi_eq hC hS hm hpm ξ
        · refine ⟨_, Or.inl rfl, σ, hσ, fun y => ?_⟩
          dsimp only
          rw [h, show (Real.pi : ℂ) / 2 - (Real.pi / 2 + I * y) = -(I * y) by ring,
            paraboloidalHc_neg]
        · refine ⟨_, Or.inr ⟨hm1, rfl⟩, -σ, neg_ne_zero.mpr hσ, fun y => ?_⟩
          dsimp only
          rw [h, show (Real.pi : ℂ) / 2 - (Real.pi / 2 + I * y) = -(I * y) by ring,
            paraboloidalHs_neg]
          ring
      · obtain ⟨σ, hσ, h | h⟩ := paraboloidalHs_neg_xi_eq hC hS hm1 hm hpm ξ
        · refine ⟨_, Or.inl rfl, σ, hσ, fun y => ?_⟩
          dsimp only
          rw [h, show (Real.pi : ℂ) / 2 - (Real.pi / 2 + I * y) = -(I * y) by ring,
            paraboloidalHc_neg]
        · refine ⟨_, Or.inr ⟨hm1, rfl⟩, -σ, neg_ne_zero.mpr hσ, fun y => ?_⟩
          dsimp only
          rw [h, show (Real.pi : ℂ) / 2 - (Real.pi / 2 + I * y) = -(I * y) by ring,
            paraboloidalHs_neg]
          ring
    obtain ⟨C₁, C₂, h₁, h₂, t₁, t₂⟩ := hpos₁ G hG
    have hD : ∀ y : ℝ, Complex.exp (ξ * Complex.cos (2 * (Real.pi / 2 + I * y)) / 4) *
        Complex.sin (Real.pi / 2 + I * y) ^ p =
        Complex.exp (-(ξ * Complex.cos (2 * (I * y))) / 4) * Complex.cos (I * y) ^ p :=
      fun y => by exact_mod_cast (asymptotic_denominator_eq ξ y p).1
    exact ⟨τ * C₁, τ * C₂, mul_ne_zero hτ h₁, mul_ne_zero hτ h₂,
      tendsto_ratio_transfer t₁ hFG hD, tendsto_ratio_transfer t₂ hFG hD⟩
  · set V : ℂ → ℂ := fun z => W (Real.pi / 2 - z)
    have hVW : ∀ z, V (Real.pi / 2 - z) = W z := fun z => by simp only [V, sub_sub_cancel]
    have hV : IsWhittakerHillSolution (η - (ξ : ℂ) ^ 2 / 8) (-((p : ℂ) + 1) * ξ) (I * ξ / 2) 1 V :=
      by simpa only [neg_mul] using hW.comp_pi_div_two_sub
    have hVper : Function.Periodic V (2 * Real.pi) := fun z => by
      simp only [V]
      rw [show (Real.pi : ℂ) / 2 - (z + 2 * Real.pi) = Real.pi / 2 - z - 2 * Real.pi by ring]
      exact hper.sub_eq _
    have hVne : V ≠ 0 := fun h => hne (funext fun z => by
      rw [← hVW z, h, Pi.zero_apply, Pi.zero_apply])
    obtain ⟨s, hs, hsW⟩ := hW.add_pi_eq hper hne hpar
    obtain ⟨t, ht, hVt⟩ : ∃ t : ℂ, (t = 1 ∨ t = -1) ∧ ∀ z, V (-z) = t * V z := by
      have hrot : ∀ z, V (-z) = s * W (-(Real.pi / 2 - z)) := fun z => by
        simp only [V]
        rw [← hsW]; congr 1; ring
      rcases hpar with he | ho
      · exact ⟨s, hs, fun z => by rw [hrot, he]⟩
      · refine ⟨-s, by rcases hs with rfl | rfl <;> norm_num, fun z => ?_⟩
        rw [hrot, ho]; simp only [V]; ring
    have hVpar : (∀ z, V (-z) = V z) ∨ (∀ z, V (-z) = -V z) := by
      rcases ht with rfl | rfl
      · exact Or.inl fun z => by rw [hVt, one_mul]
      · exact Or.inr fun z => by rw [hVt, neg_one_mul]
    have hVc : ∀ (m' : ℕ) (c : ℂ), V ≠ fun z => c * paraboloidalHc p m' z ξ := by
      intro m' c hVc
      rcases inceC_eq_zero_or_admissible hC p m' ξ with h0 | ⟨m'', hm'', hpm'', heq⟩
      · exact hVne (funext fun z => by rw [hVc]; simp [paraboloidalHc_def, h0])
      · obtain ⟨σ, -, h | ⟨-, h⟩⟩ := paraboloidalHc_neg_xi_eq hC hS hm'' hpm'' (-ξ)
        · refine hnc m'' (c * σ) (funext fun z => ?_)
          have e := h (Real.pi / 2 - z)
          rw [neg_neg, sub_sub_cancel] at e
          rw [← hVW z, hVc]
          simp only [paraboloidalHc_def, heq] at e ⊢
          rw [e]; ring
        · refine hns m'' (c * σ) (funext fun z => ?_)
          have e := h (Real.pi / 2 - z)
          rw [neg_neg, sub_sub_cancel] at e
          rw [← hVW z, hVc]
          simp only [paraboloidalHc_def, heq] at e ⊢
          rw [e]; ring
    have hVs : ∀ (m' : ℕ) (c : ℂ), V ≠ fun z => c * paraboloidalHs p m' z ξ := by
      intro m' c hVc
      rcases inceS_eq_zero_or_admissible hS p m' ξ with h0 | ⟨m'', hm1, hm'', hpm'', heq⟩
      · exact hVne (funext fun z => by rw [hVc]; simp [paraboloidalHs_def, h0])
      · obtain ⟨σ, -, h | h⟩ := paraboloidalHs_neg_xi_eq hC hS hm1 hm'' hpm'' (-ξ)
        · refine hnc m'' (c * σ) (funext fun z => ?_)
          have e := h (Real.pi / 2 - z)
          rw [neg_neg, sub_sub_cancel] at e
          rw [← hVW z, hVc]
          simp only [paraboloidalHs_def, heq] at e ⊢
          rw [e]; ring
        · refine hns m'' (c * σ) (funext fun z => ?_)
          have e := h (Real.pi / 2 - z)
          rw [neg_neg, sub_sub_cancel] at e
          rw [← hVW z, hVc]
          simp only [paraboloidalHs_def, heq] at e ⊢
          rw [e]; ring
    obtain ⟨C₁, C₂, h₁, h₂, t₁, t₂⟩ := hpos₂ η V hV hVper hVne hVpar hVc hVs
    have hWV : ∀ y : ℝ, W (Real.pi / 2 + I * y) = t * V (I * y) := fun y => by
      rw [← hVt, ← hVW]; congr 1; ring
    have hD : ∀ y : ℝ, Complex.exp (-(ξ * Complex.cos (2 * (Real.pi / 2 + I * y))) / 4) *
        Complex.sin (Real.pi / 2 + I * y) ^ (-(p : ℤ) - 2) =
        Complex.exp (ξ * Complex.cos (2 * (I * y)) / 4) * Complex.cos (I * y) ^ (-(p : ℤ) - 2) :=
      fun y => (asymptotic_denominator_eq ξ y _).2
    have ht0 : t ≠ 0 := by rcases ht with rfl | rfl <;> norm_num
    exact ⟨t * C₁, t * C₂, mul_ne_zero ht0 h₁, mul_ne_zero ht0 h₂,
      tendsto_ratio_transfer t₁ hWV hD, tendsto_ratio_transfer t₂ hWV hD⟩

end DLMF.Mathieu
