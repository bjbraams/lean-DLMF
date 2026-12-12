/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Hill.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Limits of the Ince polynomials as `ξ → 0` (DLMF 28.31.13)

For admissible `p, m`, `a_p^m(ξ), b_p^m(ξ) → m²`, `C_p^0(x, ξ) → 1/√2`, `C_p^m(x, ξ) → cos(mx)`
and `S_p^m(x, ξ) → sin(mx)` as `ξ → 0`, given the characterization of the Ince polynomials
(`inceC_spec`, `inceS_spec` in `DLMF.Mathieu.Hill.IncePolynomials`), which enters as a
hypothesis.

The proof is by subsequences. The coefficient vectors of `C_p^m(·, ξ)`, scaled to unit `ℓ¹` norm,
have a convergent subsequence. Ince's equation 28.31.3, written for the finite cosine sum,
passes to the limit: the limit `η` exists and the limit vector is an eigenvector of
`f'' + ηf = 0`, so it is `b e_k` with `η = k²`. The scaled polynomials converge to
`b cos(kx)` with their derivatives, uniformly on `ℝ`, so for small `ξ` they have exactly `k`
zeros in `[0, π)` (one in each cell where `cos(kx)` changes sign, by the intermediate value
theorem and Rolle's theorem); hence `k = m`. The normalization 28.31.12 (Parseval for the
finite sum) and the sign condition fix the scale. The sine case is the same, with the zeros
`0` and `π` of every sine Ince polynomial.

## Main results

* `ince_tendsto_xi_zero_of_spec`: DLMF 28.31.13, given the statements of `inceC_spec` and
  `inceS_spec`.
-/

public noncomputable section

open Complex Set Filter intervalIntegral
open scoped Topology

namespace DLMF.Mathieu


/-- Integrate a cosine with integer frequency over a full period. -/
private lemma integral_cos_intCast_mul (n : ℤ) :
    ∫ x in (0 : ℝ)..2 * Real.pi, Real.cos (n * x) = if n = 0 then 2 * Real.pi else 0 := by
  split_ifs with hn
  · simp [hn]
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hn', integral_cos]
    have : Real.sin (n * (2 * Real.pi)) = 0 := by
      rw [show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℤ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_int_mul_pi _
    simp [this]

/-- Orthogonality and norms of cosine modes on a full period. -/
private lemma integral_cos_mul_cos (j k : ℕ) :
    ∫ x in (0 : ℝ)..2 * Real.pi, Real.cos (j * x) * Real.cos (k * x) =
      if j = k then (if j = 0 then 2 * Real.pi else Real.pi) else 0 := by
  have e : ∀ x : ℝ, Real.cos (j * x) * Real.cos (k * x) =
      Real.cos (((j - k : ℤ) : ℝ) * x) / 2 + Real.cos (((j + k : ℤ) : ℝ) * x) / 2 := by
    intro x; push_cast
    rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_div, intervalIntegral.integral_div,
    integral_cos_intCast_mul, integral_cos_intCast_mul]
  · by_cases hjk : j = k
    · subst hjk
      by_cases hj : j = 0
      · subst hj; simp; ring
      · have : ((j : ℤ) + j) ≠ 0 := by omega
        simp [hj, this]
    · have h1 : ((j : ℤ) - k) ≠ 0 := by omega
      have h2 : ((j : ℤ) + k) ≠ 0 := by omega
      simp [hjk, h1, h2]
  all_goals exact (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- Orthogonality and norms of sine modes on a full period. -/
private lemma integral_sin_mul_sin (j k : ℕ) :
    ∫ x in (0 : ℝ)..2 * Real.pi, Real.sin (j * x) * Real.sin (k * x) =
      if j = k ∧ j ≠ 0 then Real.pi else 0 := by
  have e : ∀ x : ℝ, Real.sin (j * x) * Real.sin (k * x) =
      Real.cos (((j - k : ℤ) : ℝ) * x) / 2 - Real.cos (((j + k : ℤ) : ℝ) * x) / 2 := by
    intro x; push_cast
    rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_div, intervalIntegral.integral_div,
    integral_cos_intCast_mul, integral_cos_intCast_mul]
  · by_cases hjk : j = k
    · subst hjk
      by_cases hj : j = 0
      · subst hj; simp
      · have : ((j : ℤ) + j) ≠ 0 := by omega
        simp [hj, this]
    · have h1 : ((j : ℤ) - k) ≠ 0 := by omega
      have h2 : ((j : ℤ) + k) ≠ 0 := by omega
      simp [hjk, h1, h2]
  all_goals exact (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- Fourier coefficient of a finite cosine sum. -/
private lemma integral_sum_cos_mul_cos (F : Finset ℕ) (c : ℕ → ℝ) (j : ℕ) :
    ∫ x in (0 : ℝ)..2 * Real.pi, (∑ k ∈ F, c k * Real.cos (k * x)) * Real.cos (j * x) =
      if j ∈ F then c j * (if j = 0 then 2 * Real.pi else Real.pi) else 0 := by
  simp_rw [Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum (fun k _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul, integral_cos_mul_cos]
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']

/-- Fourier coefficient of a finite sine sum. -/
private lemma integral_sum_sin_mul_sin (F : Finset ℕ) (c : ℕ → ℝ) (j : ℕ) :
    ∫ x in (0 : ℝ)..2 * Real.pi, (∑ k ∈ F, c k * Real.sin (k * x)) * Real.sin (j * x) =
      if j ∈ F ∧ j ≠ 0 then c j * Real.pi else 0 := by
  simp_rw [Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum (fun k _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul, integral_sin_mul_sin]
  simp only [mul_ite, mul_zero]
  by_cases hj : j = 0
  · subst hj; simp
  · simp only [hj, ne_eq, not_false_eq_true, and_true]
    rw [← Finset.sum_ite_eq' F j (fun k => c k * Real.pi)]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = j
    · subst hk; simp [hj]
    · simp [hk]

/-- `|sin t| < ½` on `[-π/2, π/2]` forces `|t| < π/6`. -/
private lemma abs_lt_pi_div_six_of_abs_sin {t : ℝ} (h1 : -(Real.pi / 2) ≤ t)
    (h2 : t ≤ Real.pi / 2) (hs : |Real.sin t| < 1 / 2) : |t| < Real.pi / 6 := by
  have hp := Real.pi_pos
  by_contra hc
  rw [not_lt, le_abs'] at hc
  rcases hc with hc | hc
  · have := Real.sin_le_sin_of_le_of_le_pi_div_two h1 (by linarith) hc
    rw [Real.sin_neg, Real.sin_pi_div_six] at this
    rw [abs_lt] at hs; linarith
  · have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h2 hc
    rw [Real.sin_pi_div_six] at this
    rw [abs_lt] at hs; linarith

/-- `cos t > ½` for `|t| ≤ π/6`. -/
private lemma half_lt_cos_of_abs_le {t : ℝ} (ht : |t| ≤ Real.pi / 6) : 1 / 2 < Real.cos t := by
  have hp := Real.pi_pos
  rw [← Real.cos_abs]
  have := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) (by linarith) ht
  rw [Real.cos_pi_div_six] at this
  have h3 : (1 : ℝ) < √3 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- A continuous function with `g a * g b < 0` vanishes in `(a, b)`. -/
private lemma exists_zero_of_mul_neg {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (hab : a ≤ b)
    (h : g a * g b < 0) : ∃ c ∈ Ioo a b, g c = 0 := by
  rcases lt_or_gt_of_ne (show g a ≠ 0 by rintro h0; simp [h0] at h) with ha | ha
  · have hb : 0 < g b := by nlinarith
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo hab hg.continuousOn ⟨ha, hb⟩
    exact ⟨c, hc, hc0⟩
  · have hb : g b < 0 := by nlinarith
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo' hab hg.continuousOn ⟨hb, ha⟩
    exact ⟨c, hc, hc0⟩

section ZeroCount

variable {k : ℕ} {θ b ε : ℝ} {g g' : ℝ → ℝ}

/-- Where `|cos(kx - θπ)| ≥ ½`, a close approximation `g` of `b cos(kx - θπ)` has the same
sign. -/
private lemma pos_mul_of_half_le (hε : 4 * ε < |b|)
    (h1 : ∀ x, |g x - b * Real.cos (k * x - θ * Real.pi)| ≤ ε) {x : ℝ}
    (hx : 1 / 2 ≤ |Real.cos (k * x - θ * Real.pi)|) :
    0 < g x * (b * Real.cos (k * x - θ * Real.pi)) := by
  set c := b * Real.cos (k * x - θ * Real.pi)
  have hc : |b| / 2 ≤ |c| := by
    rw [abs_mul]; nlinarith [abs_nonneg b]
  have hd := h1 x
  have e : g x * c = c ^ 2 + c * (g x - c) := by ring
  have : |c * (g x - c)| ≤ |c| * ε := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
  have hc2 : c ^ 2 = |c| * |c| := by rw [← sq_abs, sq]
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans hd
  have hpos : 0 < |c| * (|c| - ε) := mul_pos (by linarith) (by linarith)
  rw [e]
  have := neg_abs_le (c * (g x - c))
  nlinarith

/-- The cell index `⌊(kx - θπ)/π⌋`. -/
private noncomputable def cellIdx (k : ℕ) (θ x : ℝ) : ℤ := ⌊(k * x - θ * Real.pi) / Real.pi⌋

/-- The offset of `kx - θπ` from the centre of its cell. -/
private noncomputable def cellOff (k : ℕ) (θ x : ℝ) : ℝ :=
  k * x - θ * Real.pi - cellIdx k θ x * Real.pi - Real.pi / 2

/-- The phase offset lies in the centered cell of width π. -/
private lemma cellOff_mem (k : ℕ) (θ x : ℝ) :
    -(Real.pi / 2) ≤ cellOff k θ x ∧ cellOff k θ x < Real.pi / 2 := by
  have hp := Real.pi_pos
  have h1 := Int.floor_le ((k * x - θ * Real.pi) / Real.pi)
  have h2 := Int.lt_floor_add_one ((k * x - θ * Real.pi) / Real.pi)
  rw [le_div_iff₀ hp] at h1
  rw [div_lt_iff₀ hp] at h2
  unfold cellOff cellIdx
  constructor <;> nlinarith

/-- Decompose the phase into cell index and centered offset. -/
private lemma cellOff_eq (k : ℕ) (θ x : ℝ) :
    k * x - θ * Real.pi = cellOff k θ x + Real.pi / 2 + cellIdx k θ x * Real.pi := by
  unfold cellOff; ring

/-- The absolute cosine equals the absolute sine of the cell offset. -/
private lemma abs_cos_eq (k : ℕ) (θ x : ℝ) :
    |Real.cos (k * x - θ * Real.pi)| = |Real.sin (cellOff k θ x)| := by
  rw [cellOff_eq, Real.cos_add_int_mul_pi, Real.cos_add_pi_div_two, abs_mul, abs_neg,
    abs_neg_one_zpow, one_mul]

/-- The absolute sine equals the absolute cosine of the cell offset. -/
private lemma abs_sin_eq (k : ℕ) (θ x : ℝ) :
    |Real.sin (k * x - θ * Real.pi)| = |Real.cos (cellOff k θ x)| := by
  rw [cellOff_eq, Real.sin_add_int_mul_pi, Real.sin_add_pi_div_two, abs_mul,
    abs_neg_one_zpow, one_mul]

/-- A zero of `g` lies within `π/6` of the centre of its cell. -/
private lemma abs_cellOff_lt (hε : 4 * ε < |b|)
    (h1 : ∀ x, |g x - b * Real.cos (k * x - θ * Real.pi)| ≤ ε) {x : ℝ} (hx : g x = 0) :
    |cellOff k θ x| < Real.pi / 6 := by
  have hc : |Real.sin (cellOff k θ x)| < 1 / 2 := by
    by_contra h
    have := pos_mul_of_half_le hε h1 (x := x) (by rw [abs_cos_eq]; exact not_lt.mp h)
    simp [hx] at this
  exact abs_lt_pi_div_six_of_abs_sin (cellOff_mem k θ x).1 (cellOff_mem k θ x).2.le hc

/-- Two zeros of `g` in the same cell coincide (Rolle). -/
private lemma eq_of_cellIdx_eq (hk : 1 ≤ k) (hε : 4 * ε < |b|)
    (hg : ∀ x, HasDerivAt g (g' x) x)
    (h1 : ∀ x, |g x - b * Real.cos (k * x - θ * Real.pi)| ≤ ε)
    (h2 : ∀ x, |g' x + b * k * Real.sin (k * x - θ * Real.pi)| ≤ ε) {x y : ℝ}
    (hx : g x = 0) (hy : g y = 0) (hxy : cellIdx k θ x = cellIdx k θ y) : x = y := by
  have hp := Real.pi_pos
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have key : ∀ x y, x < y → g x = 0 → g y = 0 → cellIdx k θ x = cellIdx k θ y → False := by
    intro x y hlt hx hy hxy
    obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero hlt
      (fun z _ => (hg z).continuousAt.continuousWithinAt) (hx.trans hy.symm)
      (fun z _ => hg z)
    have ax := abs_cellOff_lt hε h1 hx
    have ay := abs_cellOff_lt hε h1 hy
    -- the offset of `c` lies between those of `x` and `y`
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hcx : cellOff k θ x ≤ cellOff k θ c + (cellIdx k θ c - cellIdx k θ x) * Real.pi := by
      have := mul_nonneg hk0 (sub_nonneg.mpr hc.1.le)
      unfold cellOff; nlinarith
    have hcy : cellOff k θ c + (cellIdx k θ c - cellIdx k θ y) * Real.pi ≤ cellOff k θ y := by
      have := mul_nonneg hk0 (sub_nonneg.mpr hc.2.le)
      unfold cellOff; nlinarith
    have mc := cellOff_mem k θ c
    have hic : cellIdx k θ c = cellIdx k θ x := by
      have e1 : -Real.pi < ((cellIdx k θ c - cellIdx k θ x : ℤ) : ℝ) * Real.pi := by
        push_cast; rw [abs_lt] at ax; linarith
      have e2 : ((cellIdx k θ c - cellIdx k θ y : ℤ) : ℝ) * Real.pi < Real.pi := by
        push_cast; rw [abs_lt] at ay; linarith
      have e1' : -1 < cellIdx k θ c - cellIdx k θ x := by
        have : (-1 : ℝ) < ((cellIdx k θ c - cellIdx k θ x : ℤ) : ℝ) := by
          by_contra hh; push Not at hh; nlinarith
        exact_mod_cast this
      have e2' : cellIdx k θ c - cellIdx k θ y < 1 := by
        have := (mul_lt_iff_lt_one_left hp).mp e2; exact_mod_cast this
      omega
    rw [hic, sub_self] at hcx
    rw [hic, hxy, sub_self] at hcy
    simp only [zero_mul, add_zero] at hcx hcy
    have hoff : |cellOff k θ c| ≤ Real.pi / 6 := by
      rw [abs_le]; rw [abs_lt] at ax ay; constructor <;> linarith
    have hcos := half_lt_cos_of_abs_le hoff
    have hs : 1 / 2 < |Real.sin (k * c - θ * Real.pi)| := by
      rw [abs_sin_eq]; exact hcos.trans_le (le_abs_self _)
    have hd := h2 c
    rw [hc0, zero_add, abs_mul, abs_mul, Nat.abs_cast] at hd
    have hε0 : 0 ≤ ε := (abs_nonneg _).trans (h1 0)
    have hb : 0 < |b| := by linarith
    have : |b| * (1 / 2) < |b| * k * |Real.sin (k * c - θ * Real.pi)| := by
      have h3 : 1 / 2 < (k : ℝ) * |Real.sin (k * c - θ * Real.pi)| := by nlinarith
      rw [mul_assoc]; exact mul_lt_mul_of_pos_left h3 hb
    linarith
  rcases lt_trichotomy x y with h | h | h
  · exact (key x y h hx hy hxy).elim
  · exact h
  · exact (key y x h hy hx hxy.symm).elim

/-- The cells met by the zeros: a zero in the cell with offset `π/6` and `5π/6`. -/
private lemma exists_zero_in_cell (hk : 1 ≤ k) (hε : 4 * ε < |b|) (hgc : Continuous g)
    (h1 : ∀ x, |g x - b * Real.cos (k * x - θ * Real.pi)| ≤ ε) (i : ℤ) :
    ∃ c, ((i + θ) * Real.pi + Real.pi / 6) / k < c ∧ c < ((i + θ) * Real.pi + 5 * Real.pi / 6) / k ∧
      g c = 0 ∧ cellIdx k θ c = i := by
  have hp := Real.pi_pos
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set a := ((i + θ) * Real.pi + Real.pi / 6) / k
  set a' := ((i + θ) * Real.pi + 5 * Real.pi / 6) / k
  have ua : k * a - θ * Real.pi = Real.pi / 6 + i * Real.pi := by
    simp only [a]; field_simp; ring
  have ua' : k * a' - θ * Real.pi = (Real.pi - Real.pi / 6) + i * Real.pi := by
    simp only [a']; field_simp; ring
  set s : ℝ := (-1) ^ i
  have hs : s * s = 1 := by
    have := abs_neg_one_zpow (α := ℝ) i
    rw [← abs_mul_abs_self, this, one_mul]
  have c6 : Real.cos (Real.pi / 6) = √3 / 2 := Real.cos_pi_div_six
  have h3 : (1 : ℝ) < √3 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have ca : Real.cos (k * a - θ * Real.pi) = s * (√3 / 2) := by
    rw [ua, Real.cos_add_int_mul_pi, c6]
  have ca' : Real.cos (k * a' - θ * Real.pi) = -(s * (√3 / 2)) := by
    rw [ua', Real.cos_add_int_mul_pi, Real.cos_pi_sub, c6]; ring
  have habs : 1 / 2 ≤ |s * (√3 / 2)| := by
    rw [abs_mul, abs_neg_one_zpow, one_mul, abs_of_pos (by positivity)]; linarith
  have p1 := pos_mul_of_half_le hε h1 (x := a) (by rw [ca]; exact habs)
  have p2 := pos_mul_of_half_le hε h1 (x := a') (by rw [ca', abs_neg]; exact habs)
  rw [ca] at p1
  rw [ca'] at p2
  have hb : 0 < b ^ 2 := by
    have : 0 < |b| := lt_of_le_of_lt (by linarith [(abs_nonneg _).trans (h1 0)]) hε
    rw [← sq_abs]; positivity
  have hneg : g a * g a' < 0 := by
    have := mul_pos p1 p2
    have e : g a * (b * (s * (√3 / 2))) * (g a' * (b * -(s * (√3 / 2)))) =
        -(g a * g a') * (b ^ 2 * (s * s) * (√3 / 2) ^ 2) := by ring
    rw [e, hs, mul_one] at this
    have : 0 < b ^ 2 * (√3 / 2) ^ 2 := by positivity
    nlinarith
  have haa' : a ≤ a' := by
    simp only [a, a']; gcongr; linarith
  obtain ⟨c, hc, hc0⟩ := exists_zero_of_mul_neg hgc haa' hneg
  refine ⟨c, hc.1, hc.2, hc0, ?_⟩
  unfold cellIdx
  rw [Int.floor_eq_iff]
  have l1 : k * a < k * c := mul_lt_mul_of_pos_left hc.1 hk'
  have l2 : k * c < k * a' := mul_lt_mul_of_pos_left hc.2 hk'
  constructor
  · rw [le_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

/-- **Zero count of a `C¹` perturbation of `b cos(kx - θπ)`** on `[0, π)` (`θ = 0`: `cos`;
`θ = ½`: `sin`, where `g` has the zeros `0` and `π` of the sine): it is `k`. -/
private lemma ncard_zeros_eq (hk : 1 ≤ k) (hθ : θ = 0 ∨ θ = 1 / 2) (hε : 4 * ε < |b|)
    (hg : ∀ x, HasDerivAt g (g' x) x)
    (h1 : ∀ x, |g x - b * Real.cos (k * x - θ * Real.pi)| ≤ ε)
    (h2 : ∀ x, |g' x + b * k * Real.sin (k * x - θ * Real.pi)| ≤ ε)
    (hend : θ = 1 / 2 → g 0 = 0 ∧ g Real.pi = 0) :
    {x | x ∈ Ico 0 Real.pi ∧ g x = 0}.ncard = k := by
  classical
  have hp := Real.pi_pos
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  set Z := {x | x ∈ Ico 0 Real.pi ∧ g x = 0}
  set lo : ℤ := if θ = 0 then 0 else -1
  set T : Finset ℤ := Finset.Ico lo (lo + k)
  have hT : (T : Set ℤ).ncard = k := by
    rw [Set.ncard_coe_finset, Int.card_Ico]; simp
  have hidx : ∀ x, (cellIdx k θ x : ℝ) * Real.pi =
      k * x - θ * Real.pi - cellOff k θ x - Real.pi / 2 := by
    intro x; rw [cellOff_eq k θ x]; ring
  have hmaps : ∀ x ∈ Z, cellIdx k θ x ∈ T := by
    rintro x ⟨⟨hx0, hxπ⟩, hgx⟩
    have ho := abs_cellOff_lt hε h1 hgx
    rw [abs_lt] at ho
    have e := hidx x
    have hkx : 0 ≤ k * x := by positivity
    have hkx' : k * x < k * Real.pi := mul_lt_mul_of_pos_left hxπ (by linarith)
    simp only [T, lo, Finset.mem_Ico]
    rcases hθ with rfl | rfl
    · simp only [ite_true]
      have l1 : (-1 : ℝ) < cellIdx k 0 x := by
        by_contra hh; push Not at hh; nlinarith
      have l2 : (cellIdx k 0 x : ℝ) < k := by
        by_contra hh; push Not at hh; nlinarith
      constructor
      · have : (-1 : ℤ) < cellIdx k 0 x := by exact_mod_cast l1
        omega
      · simp only [zero_add]; exact_mod_cast l2
    · have hθ' : (1 / 2 : ℝ) ≠ 0 := by norm_num
      simp only [hθ', ite_false]
      have l1 : (-2 : ℝ) < cellIdx k (1 / 2) x := by
        by_contra hh; push Not at hh; nlinarith
      have l2 : (cellIdx k (1 / 2) x : ℝ) < k := by
        by_contra hh; push Not at hh; nlinarith
      have l1' : (-2 : ℤ) < cellIdx k (1 / 2) x := by exact_mod_cast l1
      have l2' : cellIdx k (1 / 2) x < k := by exact_mod_cast l2
      have hπ : cellIdx k (1 / 2) Real.pi = k - 1 := by
        unfold cellIdx
        rw [Int.floor_eq_iff]
        constructor
        · rw [le_div_iff₀ hp]; push_cast; nlinarith
        · rw [div_lt_iff₀ hp]; push_cast; nlinarith
      have hne : cellIdx k (1 / 2) x ≠ k - 1 := by
        intro h
        have := eq_of_cellIdx_eq hk hε hg h1 h2 hgx (hend rfl).2 (h.trans hπ.symm)
        linarith
      constructor <;> omega
  have hinj : InjOn (cellIdx k θ) Z := fun x hx y hy hxy =>
    eq_of_cellIdx_eq hk hε hg h1 h2 hx.2 hy.2 hxy
  have hZfin : Z.Finite :=
    Set.Finite.of_finite_image ((T.finite_toSet).subset (by
      rintro _ ⟨x, hx, rfl⟩; exact hmaps x hx)) hinj
  have hsurj : ∀ i ∈ T, ∃ x ∈ Z, cellIdx k θ x = i := by
    intro i hi
    simp only [T, lo, Finset.mem_Ico] at hi
    by_cases hlow : θ = 1 / 2 ∧ i = -1
    · obtain ⟨rfl, rfl⟩ := hlow
      refine ⟨0, ⟨⟨le_rfl, hp⟩, (hend rfl).1⟩, ?_⟩
      unfold cellIdx
      rw [Int.floor_eq_iff]
      constructor
      · rw [le_div_iff₀ hp]; push_cast; nlinarith
      · rw [div_lt_iff₀ hp]; push_cast; nlinarith
    obtain ⟨c, hc1, hc2, hc0, hci⟩ := exists_zero_in_cell hk hε hgc h1 i
    have hk0 : (0 : ℝ) < k := by linarith
    have hi0 : (0 : ℝ) ≤ i + θ := by
      rcases hθ with rfl | rfl
      · simp only [ite_true] at hi
        have : (0 : ℝ) ≤ i := by exact_mod_cast hi.1
        linarith
      · have hθ' : (1 / 2 : ℝ) ≠ 0 := by norm_num
        simp only [hθ', ite_false] at hi
        have : i ≠ -1 := fun h => hlow ⟨rfl, h⟩
        have : (0 : ℝ) ≤ i := by exact_mod_cast (show (0 : ℤ) ≤ i by omega)
        linarith
    have hitop : (i + θ) * Real.pi + 5 * Real.pi / 6 < k * Real.pi := by
      rcases hθ with rfl | rfl
      · simp only [ite_true, zero_add] at hi
        have : (i : ℝ) ≤ k - 1 := by
          have : i ≤ (k : ℤ) - 1 := by omega
          exact_mod_cast this
        nlinarith
      · have hθ' : (1 / 2 : ℝ) ≠ 0 := by norm_num
        simp only [hθ', ite_false] at hi
        have : (i : ℝ) ≤ k - 2 := by
          have : i ≤ (k : ℤ) - 2 := by omega
          exact_mod_cast this
        nlinarith
    refine ⟨c, ⟨⟨?_, ?_⟩, hc0⟩, hci⟩
    · refine le_trans ?_ hc1.le; positivity
    · refine hc2.trans ?_
      rw [div_lt_iff₀ hk0]; linarith
  choose! z hz using hsurj
  apply le_antisymm
  · rw [← hT]
    exact Set.ncard_le_ncard_of_injOn _ hmaps hinj T.finite_toSet
  · rw [← hT]
    refine Set.ncard_le_ncard_of_injOn z (fun i hi => (hz i hi).1) ?_ hZfin
    intro i hi j hj hij
    rw [← (hz i hi).2, ← (hz j hj).2, hij]

end ZeroCount


/-- A finite cosine sum vanishing on `ℝ` has vanishing coefficients. -/
private lemma eq_zero_of_sum_cos {F : Finset ℕ} {c : ℕ → ℝ}
    (h : ∀ x : ℝ, ∑ k ∈ F, c k * Real.cos (k * x) = 0) {j : ℕ} (hj : j ∈ F) : c j = 0 := by
  have := integral_sum_cos_mul_cos F c j
  simp only [h, zero_mul, intervalIntegral.integral_zero, hj, ite_true] at this
  have hp := Real.pi_pos
  split_ifs at this <;> nlinarith

/-- A finite sine sum vanishing on `ℝ` has vanishing coefficients (except at `0`). -/
private lemma eq_zero_of_sum_sin {F : Finset ℕ} {c : ℕ → ℝ}
    (h : ∀ x : ℝ, ∑ k ∈ F, c k * Real.sin (k * x) = 0) {j : ℕ} (hj : j ∈ F) (hj0 : j ≠ 0) :
    c j = 0 := by
  have := integral_sum_sin_mul_sin F c j
  simp only [h, zero_mul, intervalIntegral.integral_zero, hj, hj0, ne_eq, not_false_eq_true,
    and_self, ite_true] at this
  have hp := Real.pi_pos
  nlinarith

/-- Parseval for a finite cosine sum. -/
private lemma integral_sum_cos_sq (F : Finset ℕ) (c : ℕ → ℝ) :
    ∫ x in (0 : ℝ)..2 * Real.pi, (∑ k ∈ F, c k * Real.cos (k * x)) ^ 2 =
      ∑ k ∈ F, c k ^ 2 * (if k = 0 then 2 * Real.pi else Real.pi) := by
  have e : ∀ x : ℝ, (∑ k ∈ F, c k * Real.cos (k * x)) ^ 2 =
      ∑ j ∈ F, c j * ((∑ k ∈ F, c k * Real.cos (k * x)) * Real.cos (j * x)) := by
    intro x; rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum (fun j _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [intervalIntegral.integral_const_mul, integral_sum_cos_mul_cos]
  simp only [hj, ↓reduceIte]; ring

/-- Parseval for a finite sine sum. -/
private lemma integral_sum_sin_sq (F : Finset ℕ) (c : ℕ → ℝ) (hF : 0 ∉ F) :
    ∫ x in (0 : ℝ)..2 * Real.pi, (∑ k ∈ F, c k * Real.sin (k * x)) ^ 2 =
      ∑ k ∈ F, c k ^ 2 * Real.pi := by
  have e : ∀ x : ℝ, (∑ k ∈ F, c k * Real.sin (k * x)) ^ 2 =
      ∑ j ∈ F, c j * ((∑ k ∈ F, c k * Real.sin (k * x)) * Real.sin (j * x)) := by
    intro x; rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum (fun j _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj0 : j ≠ 0 := fun h => hF (h ▸ hj)
  rw [intervalIntegral.integral_const_mul, integral_sum_sin_mul_sin]
  simp only [hj, ne_eq, hj0, not_false_eq_true, and_self, ↓reduceIte]; ring

/-- Ince's equation for a cosine sum, in terms of the coefficients, on the real line. -/
private lemma cos_sum_identity {F : Finset ℕ} {A : ℕ → ℝ} {f : ℂ → ℂ} {ξ η : ℝ} {p : ℕ}
    (hf : ∀ z, f z = ∑ k ∈ F, (A k : ℂ) * Complex.cos (k * z))
    (hs : IsInceSolution ξ η p f) (x : ℝ) :
    ∑ k ∈ F, A k * k ^ 2 * Real.cos (k * x) =
      -(ξ * Real.sin (2 * x)) * ∑ k ∈ F, A k * k * Real.sin (k * x) +
        (η - p * ξ * Real.cos (2 * x)) * ∑ k ∈ F, A k * Real.cos (k * x) := by
  have hfe : f = fun z => ∑ k ∈ F, (A k : ℂ) * Complex.cos (k * z) := funext hf
  have d1 : ∀ z : ℂ, HasDerivAt f (∑ k ∈ F, -((A k : ℂ) * k * Complex.sin (k * z))) z := by
    intro z; rw [hfe]
    refine HasDerivAt.fun_sum fun k _ => ?_
    have := (((hasDerivAt_id' z).const_mul (k : ℂ)).ccos).const_mul (A k : ℂ)
    convert this using 1; ring
  have hd : deriv f = fun z => ∑ k ∈ F, -((A k : ℂ) * k * Complex.sin (k * z)) :=
    funext fun z => (d1 z).deriv
  have d2 : HasDerivAt (deriv f) (∑ k ∈ F, -((A k : ℂ) * k ^ 2 * Complex.cos (k * x))) x := by
    rw [hd]
    refine HasDerivAt.fun_sum fun k _ => ?_
    have := ((((hasDerivAt_id' (x : ℂ)).const_mul (k : ℂ)).csin).const_mul
      ((A k : ℂ) * k)).neg
    convert this using 1; ring
  have h := d2.unique (hs.2 x)
  rw [hd, hf] at h
  apply Complex.ofReal_injective
  push_cast
  simp only [Finset.sum_neg_distrib] at h
  linear_combination -h


/-- The subsequence step for `a_p^m` and `C_p^m` as `ξ → 0`. -/
private lemma exists_subseq_tendsto_cos {p m : ℕ}
    (hC : ∀ ξ : ℝ, IsInceCosPoly p (fun z => inceC p m z ξ) ∧
      IsInceSolution ξ (inceA p m ξ) p (fun z => inceC p m z ξ) ∧
      zerosIco (fun z => inceC p m z ξ) = m ∧
      (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceC p m x ξ ^ 2 = 1 ∧
      0 < (inceC p m 0 ξ).re)
    {ξs : ℕ → ℝ} (hξ : Tendsto ξs atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, Tendsto (fun n => inceA p m (ξs (φ n))) atTop (𝓝 ((m : ℝ) ^ 2)) ∧
      ∀ x : ℝ, Tendsto (fun n => inceC p m x (ξs (φ n))) atTop
        (𝓝 ((Real.cos (m * x) / Real.sqrt (if m = 0 then 2 else 1) : ℝ) : ℂ)) := by
  classical
  have hp := Real.pi_pos
  set F := inceFrequencies p
  choose A hA using fun n => (hC (ξs n)).1
  have hA : ∀ n z, inceC p m z (ξs n) = ∑ k ∈ F, (A n k : ℂ) * Complex.cos (k * z) :=
    fun n z => hA n z
  set s : ℕ → ℝ := fun n => ∑ k ∈ F, |A n k|
  have hreal : ∀ n (x : ℝ),
      inceC p m x (ξs n) = ((∑ k ∈ F, A n k * Real.cos (k * x) : ℝ) : ℂ) := by
    intro n x; rw [hA n]; push_cast; rfl
  have hs : ∀ n, 0 < s n := by
    intro n
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun h => ?_)
    have h0 : ∀ k ∈ F, A n k = 0 := fun k hk => abs_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp h.symm k hk)
    have := (hC (ξs n)).2.2.2.2
    have e := hreal n 0
    rw [Finset.sum_eq_zero (fun k hk => by rw [h0 k hk, zero_mul])] at e
    push_cast at e
    rw [e] at this; simp at this
  set Bv : ℕ → (F → ℝ) := fun n k => A n k / s n
  have hBv : ∀ n, Bv n ∈ Metric.closedBall (0 : F → ℝ) 1 := by
    intro n; rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro k; rw [Real.norm_eq_abs, abs_div, abs_of_pos (hs n), div_le_one (hs n)]
    exact Finset.single_le_sum (f := fun k => |A n k|) (fun _ _ => abs_nonneg _) k.2
  obtain ⟨bv, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hBv
  set b : ℕ → ℝ := fun k => if h : k ∈ F then bv ⟨k, h⟩ else 0
  set B : ℕ → ℕ → ℝ := fun n k => A (φ n) k / s (φ n)
  have hB : ∀ k ∈ F, Tendsto (fun n => B n k) atTop (𝓝 (b k)) := by
    intro k hk
    have := tendsto_pi_nhds.mp hlim ⟨k, hk⟩
    simpa [b, hk, Bv, B, Function.comp_def] using this
  have hsum1 : ∑ k ∈ F, |b k| = 1 := by
    have h1 : ∀ n, ∑ k ∈ F, |B n k| = 1 := by
      intro n; simp only [B, abs_div, abs_of_pos (hs _)]
      rw [← Finset.sum_div]; exact div_self (hs _).ne'
    have := tendsto_finsetSum F (fun k hk => (hB k hk).abs)
    simp only [h1] at this
    exact (tendsto_nhds_unique tendsto_const_nhds this).symm
  have hdiv : ∀ n (g : ℕ → ℝ), ∑ k ∈ F, B n k * g k = (∑ k ∈ F, A (φ n) k * g k) / s (φ n) := by
    intro n g; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by simp only [B]; ring
  have hE : ∀ n (x : ℝ), ∑ k ∈ F, B n k * (k ^ 2 * Real.cos (k * x)) =
      -(ξs (φ n) * Real.sin (2 * x)) * ∑ k ∈ F, B n k * (k * Real.sin (k * x)) +
        (inceA p m (ξs (φ n)) - p * ξs (φ n) * Real.cos (2 * x)) *
          ∑ k ∈ F, B n k * Real.cos (k * x) := by
    intro n x
    have h := cos_sum_identity (hA (φ n)) (hC (ξs (φ n))).2.1 x
    rw [hdiv, hdiv, hdiv n (fun k => Real.cos (k * x))]
    simp only [← mul_assoc]
    rw [h]; field_simp
  have hξφ : Tendsto (fun n => ξs (φ n)) atTop (𝓝 0) := hξ.comp hφ.tendsto_atTop
  have hT : ∀ g : ℕ → ℝ, Tendsto (fun n => ∑ k ∈ F, B n k * g k) atTop
      (𝓝 (∑ k ∈ F, b k * g k)) := fun g =>
    tendsto_finsetSum F fun k hk => (hB k hk).mul_const _
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, ∑ k ∈ F, b k * Real.cos (k * x₀) ≠ 0 := by
    by_contra h; push Not at h
    rw [Finset.sum_eq_zero (fun k hk => by rw [eq_zero_of_sum_cos h hk, abs_zero])] at hsum1
    exact zero_ne_one hsum1
  set ηs := (∑ k ∈ F, b k * (k ^ 2 * Real.cos (k * x₀))) / ∑ k ∈ F, b k * Real.cos (k * x₀)
  have hη : Tendsto (fun n => inceA p m (ξs (φ n))) atTop (𝓝 ηs) := by
    have hden := hT (fun k => Real.cos (k * x₀))
    have hlimit := (((hT (fun k => k ^ 2 * Real.cos (k * x₀))).add
      ((hξφ.mul_const (Real.sin (2 * x₀))).mul (hT (fun k => k * Real.sin (k * x₀))))).div
        hden hx₀).add ((hξφ.const_mul (p : ℝ)).mul_const (Real.cos (2 * x₀)))
    simp only [zero_mul, add_zero, mul_zero] at hlimit
    refine hlimit.congr' ?_
    filter_upwards [hden.eventually_ne hx₀] with n hn
    have := hE n x₀
    simp only [Pi.div_apply]
    rw [div_add' _ _ _ hn, div_eq_iff hn]
    simp only [← mul_assoc] at this ⊢
    linear_combination this
  have hlimid : ∀ x : ℝ, ∑ k ∈ F, (b k * k ^ 2 - ηs * b k) * Real.cos (k * x) = 0 := by
    intro x
    have L := (hT (fun k => k ^ 2 * Real.cos (k * x))).congr (fun n => hE n x)
    have R := ((hξφ.mul_const (Real.sin (2 * x))).neg.mul
      (hT (fun k => k * Real.sin (k * x)))).add
        ((hη.sub ((hξφ.const_mul (p : ℝ)).mul_const (Real.cos (2 * x)))).mul
          (hT (fun k => Real.cos (k * x))))
    have e := tendsto_nhds_unique L R
    simp only [zero_mul, neg_zero, mul_zero, sub_zero, zero_add] at e
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [e]; ring
  obtain ⟨k₀, hk₀F, hbk₀⟩ : ∃ k ∈ F, b k ≠ 0 := by
    by_contra h; push Not at h
    rw [Finset.sum_eq_zero (fun k hk => by rw [h k hk, abs_zero])] at hsum1
    exact zero_ne_one hsum1
  have hcoef : ∀ k ∈ F, b k * ((k : ℝ) ^ 2 - ηs) = 0 := fun k hk => by
    have := eq_zero_of_sum_cos hlimid hk; linear_combination this
  have hηs : ηs = (k₀ : ℝ) ^ 2 := by
    rcases mul_eq_zero.mp (hcoef k₀ hk₀F) with h | h
    · exact absurd h hbk₀
    · linarith
  have hbz : ∀ k ∈ F, k ≠ k₀ → b k = 0 := by
    intro k hk hne
    rcases mul_eq_zero.mp (hcoef k hk) with h | h
    · exact h
    · rw [hηs, sub_eq_zero] at h
      have h2 : k ^ 2 = k₀ ^ 2 := by exact_mod_cast h
      exact absurd (Nat.pow_left_injective two_ne_zero h2) hne
  have hcol : ∀ g : ℕ → ℝ, ∑ k ∈ F, b k * g k = b k₀ * g k₀ := fun g =>
    Finset.sum_eq_single k₀ (fun k hk hne => by rw [hbz k hk hne, zero_mul])
      (fun h => absurd hk₀F h)
  set δ : ℕ → ℝ := fun n => ∑ k ∈ F, ((k : ℝ) + 1) * |B n k - b k|
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have := tendsto_finsetSum F
      (fun k hk => (((hB k hk).sub_const (b k)).abs).const_mul ((k : ℝ) + 1))
    simpa using this
  have hb0 : 0 < |b k₀| := abs_pos.mpr hbk₀
  have hmk : m = k₀ := by
    obtain ⟨n, hn⟩ := (hδ.eventually (gt_mem_nhds (show 0 < |b k₀| / 4 by positivity))).exists
    have hz := (hC (ξs (φ n))).2.2.1
    set G : ℝ → ℝ := fun x => ∑ k ∈ F, B n k * Real.cos (k * x)
    have hZ : {x : ℝ | x ∈ Ico 0 Real.pi ∧ inceC p m x (ξs (φ n)) = 0} =
        {x | x ∈ Ico 0 Real.pi ∧ G x = 0} := by
      refine Set.ext fun x => and_congr_right fun _ => ?_
      rw [hreal, Complex.ofReal_eq_zero]
      simp only [G, hdiv n (fun k => Real.cos (k * x)), div_eq_zero_iff, (hs _).ne', or_false]
    rw [zerosIco_def, hZ] at hz
    have hδn : ∀ g : ℕ → ℝ, (∀ k, |g k| ≤ (k : ℝ) + 1) →
        |∑ k ∈ F, B n k * g k - b k₀ * g k₀| ≤ δ n := by
      intro g hg
      rw [← hcol g, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [← sub_mul, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hg k) (abs_nonneg _)
    have h1 : ∀ x : ℝ, |G x - b k₀ * Real.cos (k₀ * x - 0 * Real.pi)| ≤ δ n := by
      intro x
      rw [zero_mul, sub_zero]
      refine hδn (fun k => Real.cos (k * x)) fun k => ?_
      have := Real.abs_cos_le_one (k * x); linarith
    rcases Nat.eq_zero_or_pos k₀ with h0 | hpos
    · subst h0
      have : {x | x ∈ Ico 0 Real.pi ∧ G x = 0} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun x ⟨_, hx⟩ => ?_
        have := h1 x
        simp only [CharP.cast_eq_zero, zero_mul, sub_zero, Real.cos_zero, mul_one, hx,
          zero_sub, abs_neg] at this
        linarith
      rw [this, Set.ncard_empty] at hz
      exact hz.symm
    · have hg : ∀ x, HasDerivAt G (∑ k ∈ F, B n k * -(k * Real.sin (k * x))) x := by
        intro x
        refine HasDerivAt.fun_sum fun k _ => ?_
        have := (((hasDerivAt_id' x).const_mul (k : ℝ)).cos).const_mul (B n k)
        convert this using 1; ring
      have h2 : ∀ x : ℝ, |∑ k ∈ F, B n k * -(k * Real.sin (k * x)) +
          b k₀ * k₀ * Real.sin (k₀ * x - 0 * Real.pi)| ≤ δ n := by
        intro x
        rw [zero_mul, sub_zero]
        have := hδn (fun k => -(k * Real.sin (k * x))) fun k => by
          rw [abs_neg, abs_mul, Nat.abs_cast]
          have := Real.abs_sin_le_one (k * x)
          nlinarith [Nat.cast_nonneg (α := ℝ) k]
        convert this using 2; ring
      have := ncard_zeros_eq (θ := 0) hpos (Or.inl rfl) (by linarith) hg h1 h2 (by norm_num)
      rw [this] at hz
      exact hz.symm
  subst hmk
  refine ⟨φ, hηs ▸ hη, fun x => ?_⟩
  set c : ℕ → ℝ := fun k => if k = 0 then 2 else 1
  have hc0 : 0 < c m := by simp only [c]; split_ifs <;> norm_num
  -- the sign of `b m`
  have hbpos : 0 < b m := by
    have hpos : ∀ n, 0 < ∑ k ∈ F, B n k * Real.cos (k * 0) := by
      intro n
      have h := (hC (ξs (φ n))).2.2.2.2
      have e := hreal (φ n) 0
      rw [Complex.ofReal_zero] at e
      rw [e, Complex.ofReal_re] at h
      rw [hdiv]; exact div_pos h (hs _)
    have := ge_of_tendsto' (hT (fun k => Real.cos (k * 0))) fun n => (hpos n).le
    rw [hcol] at this
    simp only [mul_zero, Real.cos_zero, mul_one] at this
    exact lt_of_le_of_ne this (Ne.symm hbk₀)
  -- the normalization
  have hN : ∀ n, s (φ n) ^ 2 * ∑ k ∈ F, B n k * (B n k * c k) = 1 := by
    intro n
    have h := (hC (ξs (φ n))).2.2.2.1
    simp_rw [hreal, ← Complex.ofReal_pow, intervalIntegral.integral_ofReal,
      integral_sum_cos_sq] at h
    have h' : ∑ k ∈ F, A (φ n) k ^ 2 * (if k = 0 then 2 * Real.pi else Real.pi) = Real.pi := by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      field_simp at h
      exact_mod_cast h
    have e : ∑ k ∈ F, B n k * (B n k * c k) =
        (∑ k ∈ F, A (φ n) k ^ 2 * (if k = 0 then 2 * Real.pi else Real.pi)) /
          (Real.pi * s (φ n) ^ 2) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := (hs (φ n)).ne'
      simp only [B, c]; split_ifs <;> field_simp
    rw [e, h']
    have := (hs (φ n)).ne'
    field_simp
  set Ns := ∑ k ∈ F, b k * (b k * c k)
  have hNs : Ns = b m ^ 2 * c m := by simp only [Ns]; rw [hcol]; ring
  have hNpos : 0 < Ns := by rw [hNs]; positivity
  have hNl : Tendsto (fun n => ∑ k ∈ F, B n k * (B n k * c k)) atTop (𝓝 Ns) :=
    tendsto_finsetSum F fun k hk => (hB k hk).mul ((hB k hk).mul_const _)
  have es : ∀ n, s (φ n) = 1 / Real.sqrt (∑ k ∈ F, B n k * (B n k * c k)) := by
    intro n
    have h := hN n
    have hsn := (hs (φ n)).ne'
    have : ∑ k ∈ F, B n k * (B n k * c k) = (1 / s (φ n)) ^ 2 := by
      rw [div_pow, one_pow, eq_div_iff (pow_ne_zero 2 hsn)]; linear_combination h
    rw [this, Real.sqrt_sq (by have := hs (φ n); positivity)]; field_simp
  have hsl : Tendsto (fun n => s (φ n)) atTop (𝓝 (1 / Real.sqrt Ns)) := by
    simp_rw [es]
    exact tendsto_const_nhds.div hNl.sqrt (Real.sqrt_ne_zero'.mpr hNpos)
  have hval : ∀ n, inceC p m x (ξs (φ n)) =
      ((s (φ n) * ∑ k ∈ F, B n k * Real.cos (k * x) : ℝ) : ℂ) := by
    intro n
    rw [hreal, hdiv n (fun k => Real.cos (k * x)), mul_div_cancel₀ _ (hs (φ n)).ne']
  simp_rw [hval]
  refine (Complex.continuous_ofReal.tendsto _).comp ?_
  convert hsl.mul (hT (fun k => Real.cos (k * x))) using 2
  rw [hcol, hNs, Real.sqrt_mul (by positivity), Real.sqrt_sq hbpos.le]
  have := Real.sqrt_pos.mpr hc0
  field_simp
  rfl

/-- Ince's equation for a sine sum, in terms of the coefficients, on the real line. -/
private lemma sin_sum_identity {F : Finset ℕ} {A : ℕ → ℝ} {f : ℂ → ℂ} {ξ η : ℝ} {p : ℕ}
    (hf : ∀ z, f z = ∑ k ∈ F, (A k : ℂ) * Complex.sin (k * z))
    (hs : IsInceSolution ξ η p f) (x : ℝ) :
    ∑ k ∈ F, A k * k ^ 2 * Real.sin (k * x) =
      ξ * Real.sin (2 * x) * ∑ k ∈ F, A k * k * Real.cos (k * x) +
        (η - p * ξ * Real.cos (2 * x)) * ∑ k ∈ F, A k * Real.sin (k * x) := by
  have hfe : f = fun z => ∑ k ∈ F, (A k : ℂ) * Complex.sin (k * z) := funext hf
  have d1 : ∀ z : ℂ, HasDerivAt f (∑ k ∈ F, (A k : ℂ) * k * Complex.cos (k * z)) z := by
    intro z; rw [hfe]
    refine HasDerivAt.fun_sum fun k _ => ?_
    have := (((hasDerivAt_id' z).const_mul (k : ℂ)).csin).const_mul (A k : ℂ)
    convert this using 1; ring
  have hd : deriv f = fun z => ∑ k ∈ F, (A k : ℂ) * k * Complex.cos (k * z) :=
    funext fun z => (d1 z).deriv
  have d2 : HasDerivAt (deriv f) (∑ k ∈ F, -((A k : ℂ) * k ^ 2 * Complex.sin (k * x))) x := by
    rw [hd]
    refine HasDerivAt.fun_sum fun k _ => ?_
    have := (((hasDerivAt_id' (x : ℂ)).const_mul (k : ℂ)).ccos).const_mul ((A k : ℂ) * k)
    convert this using 1; ring
  have h := d2.unique (hs.2 x)
  rw [hd, hf] at h
  apply Complex.ofReal_injective
  push_cast
  simp only [Finset.sum_neg_distrib] at h
  linear_combination -h

/-- The subsequence step for `b_p^m` and `S_p^m` as `ξ → 0`. -/
private lemma exists_subseq_tendsto_sin {p m : ℕ}
    (hS : ∀ ξ : ℝ, IsInceSinPoly p (fun z => inceS p m z ξ) ∧
      IsInceSolution ξ (inceB p m ξ) p (fun z => inceS p m z ξ) ∧
      zerosIco (fun z => inceS p m z ξ) = m ∧
      (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceS p m x ξ ^ 2 = 1 ∧
      0 < (deriv (fun z => inceS p m z ξ) 0).re)
    {ξs : ℕ → ℝ} (hξ : Tendsto ξs atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, Tendsto (fun n => inceB p m (ξs (φ n))) atTop (𝓝 ((m : ℝ) ^ 2)) ∧
      ∀ x : ℝ, Tendsto (fun n => inceS p m x (ξs (φ n))) atTop
        (𝓝 ((Real.sin (m * x) : ℝ) : ℂ)) := by
  classical
  have hp := Real.pi_pos
  set F := (inceFrequencies p).erase 0
  have hF0 : 0 ∉ F := Finset.notMem_erase 0 _
  choose A hA using fun n => (hS (ξs n)).1
  have hA : ∀ n z, inceS p m z (ξs n) = ∑ k ∈ F, (A n k : ℂ) * Complex.sin (k * z) := by
    intro n z
    rw [Finset.sum_erase _ (by simp)]
    exact hA n z
  set s : ℕ → ℝ := fun n => ∑ k ∈ F, |A n k|
  have hreal : ∀ n (x : ℝ),
      inceS p m x (ξs n) = ((∑ k ∈ F, A n k * Real.sin (k * x) : ℝ) : ℂ) := by
    intro n x; rw [hA n]; push_cast; rfl
  have hder : ∀ n, deriv (fun z => inceS p m z (ξs n)) 0 = ((∑ k ∈ F, A n k * k : ℝ) : ℂ) := by
    intro n
    have hfe : (fun z => inceS p m z (ξs n)) =
        fun z => ∑ k ∈ F, (A n k : ℂ) * Complex.sin (k * z) := funext (hA n)
    rw [hfe]
    have : HasDerivAt (fun z : ℂ => ∑ k ∈ F, (A n k : ℂ) * Complex.sin (k * z))
        (∑ k ∈ F, (A n k : ℂ) * (Complex.cos (k * 0) * (k * 1))) 0 :=
      HasDerivAt.fun_sum fun k _ =>
        (((hasDerivAt_id' (0 : ℂ)).const_mul (k : ℂ)).csin).const_mul (A n k : ℂ)
    rw [this.deriv]; push_cast; simp
  have hs : ∀ n, 0 < s n := by
    intro n
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun h => ?_)
    have h0 : ∀ k ∈ F, A n k = 0 := fun k hk => abs_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp h.symm k hk)
    have := (hS (ξs n)).2.2.2.2
    rw [hder, Finset.sum_eq_zero (fun k hk => by rw [h0 k hk, zero_mul])] at this
    simp at this
  set Bv : ℕ → (F → ℝ) := fun n k => A n k / s n
  have hBv : ∀ n, Bv n ∈ Metric.closedBall (0 : F → ℝ) 1 := by
    intro n; rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro k; rw [Real.norm_eq_abs, abs_div, abs_of_pos (hs n), div_le_one (hs n)]
    exact Finset.single_le_sum (f := fun k => |A n k|) (fun _ _ => abs_nonneg _) k.2
  obtain ⟨bv, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hBv
  set b : ℕ → ℝ := fun k => if h : k ∈ F then bv ⟨k, h⟩ else 0
  set B : ℕ → ℕ → ℝ := fun n k => A (φ n) k / s (φ n)
  have hB : ∀ k ∈ F, Tendsto (fun n => B n k) atTop (𝓝 (b k)) := by
    intro k hk
    have := tendsto_pi_nhds.mp hlim ⟨k, hk⟩
    simpa [b, hk, Bv, B, Function.comp_def] using this
  have hsum1 : ∑ k ∈ F, |b k| = 1 := by
    have h1 : ∀ n, ∑ k ∈ F, |B n k| = 1 := by
      intro n; simp only [B, abs_div, abs_of_pos (hs _)]
      rw [← Finset.sum_div]; exact div_self (hs _).ne'
    have := tendsto_finsetSum F (fun k hk => (hB k hk).abs)
    simp only [h1] at this
    exact (tendsto_nhds_unique tendsto_const_nhds this).symm
  have hdiv : ∀ n (g : ℕ → ℝ), ∑ k ∈ F, B n k * g k = (∑ k ∈ F, A (φ n) k * g k) / s (φ n) := by
    intro n g; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by simp only [B]; ring
  have hE : ∀ n (x : ℝ), ∑ k ∈ F, B n k * (k ^ 2 * Real.sin (k * x)) =
      ξs (φ n) * Real.sin (2 * x) * ∑ k ∈ F, B n k * (k * Real.cos (k * x)) +
        (inceB p m (ξs (φ n)) - p * ξs (φ n) * Real.cos (2 * x)) *
          ∑ k ∈ F, B n k * Real.sin (k * x) := by
    intro n x
    have h := sin_sum_identity (hA (φ n)) (hS (ξs (φ n))).2.1 x
    rw [hdiv, hdiv, hdiv n (fun k => Real.sin (k * x))]
    simp only [← mul_assoc]
    rw [h]; field_simp
  have hξφ : Tendsto (fun n => ξs (φ n)) atTop (𝓝 0) := hξ.comp hφ.tendsto_atTop
  have hT : ∀ g : ℕ → ℝ, Tendsto (fun n => ∑ k ∈ F, B n k * g k) atTop
      (𝓝 (∑ k ∈ F, b k * g k)) := fun g =>
    tendsto_finsetSum F fun k hk => (hB k hk).mul_const _
  have hk0 : ∀ k ∈ F, k ≠ 0 := fun k hk h => hF0 (h ▸ hk)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, ∑ k ∈ F, b k * Real.sin (k * x₀) ≠ 0 := by
    by_contra h; push Not at h
    rw [Finset.sum_eq_zero (fun k hk => by
      rw [eq_zero_of_sum_sin h hk (hk0 k hk), abs_zero])] at hsum1
    exact zero_ne_one hsum1
  set ηs := (∑ k ∈ F, b k * (k ^ 2 * Real.sin (k * x₀))) / ∑ k ∈ F, b k * Real.sin (k * x₀)
  have hη : Tendsto (fun n => inceB p m (ξs (φ n))) atTop (𝓝 ηs) := by
    have hden := hT (fun k => Real.sin (k * x₀))
    have hlimit := (((hT (fun k => k ^ 2 * Real.sin (k * x₀))).sub
      ((hξφ.mul_const (Real.sin (2 * x₀))).mul (hT (fun k => k * Real.cos (k * x₀))))).div
        hden hx₀).add ((hξφ.const_mul (p : ℝ)).mul_const (Real.cos (2 * x₀)))
    simp only [zero_mul, sub_zero, add_zero, mul_zero] at hlimit
    refine hlimit.congr' ?_
    filter_upwards [hden.eventually_ne hx₀] with n hn
    have := hE n x₀
    simp only [Pi.div_apply]
    rw [div_add' _ _ _ hn, div_eq_iff hn]
    simp only [← mul_assoc] at this ⊢
    linear_combination this
  have hlimid : ∀ x : ℝ, ∑ k ∈ F, (b k * k ^ 2 - ηs * b k) * Real.sin (k * x) = 0 := by
    intro x
    have L := (hT (fun k => k ^ 2 * Real.sin (k * x))).congr (fun n => hE n x)
    have R := ((hξφ.mul_const (Real.sin (2 * x))).mul
      (hT (fun k => k * Real.cos (k * x)))).add
        ((hη.sub ((hξφ.const_mul (p : ℝ)).mul_const (Real.cos (2 * x)))).mul
          (hT (fun k => Real.sin (k * x))))
    have e := tendsto_nhds_unique L R
    simp only [zero_mul, mul_zero, sub_zero, zero_add] at e
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [e]; ring
  obtain ⟨k₀, hk₀F, hbk₀⟩ : ∃ k ∈ F, b k ≠ 0 := by
    by_contra h; push Not at h
    rw [Finset.sum_eq_zero (fun k hk => by rw [h k hk, abs_zero])] at hsum1
    exact zero_ne_one hsum1
  have hcoef : ∀ k ∈ F, b k * ((k : ℝ) ^ 2 - ηs) = 0 := fun k hk => by
    have := eq_zero_of_sum_sin hlimid hk (hk0 k hk); linear_combination this
  have hηs : ηs = (k₀ : ℝ) ^ 2 := by
    rcases mul_eq_zero.mp (hcoef k₀ hk₀F) with h | h
    · exact absurd h hbk₀
    · linarith
  have hbz : ∀ k ∈ F, k ≠ k₀ → b k = 0 := by
    intro k hk hne
    rcases mul_eq_zero.mp (hcoef k hk) with h | h
    · exact h
    · rw [hηs, sub_eq_zero] at h
      have h2 : k ^ 2 = k₀ ^ 2 := by exact_mod_cast h
      exact absurd (Nat.pow_left_injective two_ne_zero h2) hne
  have hcol : ∀ g : ℕ → ℝ, ∑ k ∈ F, b k * g k = b k₀ * g k₀ := fun g =>
    Finset.sum_eq_single k₀ (fun k hk hne => by rw [hbz k hk hne, zero_mul])
      (fun h => absurd hk₀F h)
  set δ : ℕ → ℝ := fun n => ∑ k ∈ F, ((k : ℝ) + 1) * |B n k - b k|
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have := tendsto_finsetSum F
      (fun k hk => (((hB k hk).sub_const (b k)).abs).const_mul ((k : ℝ) + 1))
    simpa using this
  have hb0 : 0 < |b k₀| := abs_pos.mpr hbk₀
  have hk₀1 : 1 ≤ k₀ := Nat.one_le_iff_ne_zero.mpr (hk0 k₀ hk₀F)
  have hmk : m = k₀ := by
    obtain ⟨n, hn⟩ := (hδ.eventually (gt_mem_nhds (show 0 < |b k₀| / 4 by positivity))).exists
    have hz := (hS (ξs (φ n))).2.2.1
    set G : ℝ → ℝ := fun x => ∑ k ∈ F, B n k * Real.sin (k * x)
    have hZ : {x : ℝ | x ∈ Ico 0 Real.pi ∧ inceS p m x (ξs (φ n)) = 0} =
        {x | x ∈ Ico 0 Real.pi ∧ G x = 0} := by
      refine Set.ext fun x => and_congr_right fun _ => ?_
      rw [hreal, Complex.ofReal_eq_zero]
      simp only [G, hdiv n (fun k => Real.sin (k * x)), div_eq_zero_iff, (hs _).ne', or_false]
    rw [zerosIco_def, hZ] at hz
    have hδn : ∀ g : ℕ → ℝ, (∀ k, |g k| ≤ (k : ℝ) + 1) →
        |∑ k ∈ F, B n k * g k - b k₀ * g k₀| ≤ δ n := by
      intro g hg
      rw [← hcol g, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [← sub_mul, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hg k) (abs_nonneg _)
    have h1 : ∀ x : ℝ, |G x - b k₀ * Real.cos (k₀ * x - 1 / 2 * Real.pi)| ≤ δ n := by
      intro x
      rw [show k₀ * x - 1 / 2 * Real.pi = k₀ * x - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
      refine hδn (fun k => Real.sin (k * x)) fun k => ?_
      have := Real.abs_sin_le_one (k * x); linarith
    have hg : ∀ x, HasDerivAt G (∑ k ∈ F, B n k * (k * Real.cos (k * x))) x := by
      intro x
      refine HasDerivAt.fun_sum fun k _ => ?_
      have := (((hasDerivAt_id' x).const_mul (k : ℝ)).sin).const_mul (B n k)
      convert this using 1; ring
    have h2 : ∀ x : ℝ, |∑ k ∈ F, B n k * (k * Real.cos (k * x)) +
        b k₀ * k₀ * Real.sin (k₀ * x - 1 / 2 * Real.pi)| ≤ δ n := by
      intro x
      rw [show k₀ * x - 1 / 2 * Real.pi = k₀ * x - Real.pi / 2 by ring, Real.sin_sub_pi_div_two]
      have := hδn (fun k => k * Real.cos (k * x)) fun k => by
        rw [abs_mul, Nat.abs_cast]
        have := Real.abs_cos_le_one (k * x)
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      convert this using 2; ring
    have hend : (1 / 2 : ℝ) = 1 / 2 → G 0 = 0 ∧ G Real.pi = 0 := fun _ => by
      refine ⟨by simp [G], Finset.sum_eq_zero fun k _ => ?_⟩
      rw [Real.sin_nat_mul_pi, mul_zero]
    have := ncard_zeros_eq (θ := 1 / 2) hk₀1 (Or.inr rfl) (by linarith) hg h1 h2 hend
    rw [this] at hz
    exact hz.symm
  subst hmk
  refine ⟨φ, hηs ▸ hη, fun x => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hk₀1
  -- the sign of `b m`
  have hbpos : 0 < b m := by
    have hpos : ∀ n, 0 < ∑ k ∈ F, B n k * k := by
      intro n
      have h := (hS (ξs (φ n))).2.2.2.2
      rw [hder, Complex.ofReal_re] at h
      rw [hdiv]; exact div_pos h (hs _)
    have := ge_of_tendsto' (hT (fun k => (k : ℝ))) fun n => (hpos n).le
    rw [hcol] at this
    rcases (mul_nonneg_iff_of_pos_right hm0).mp this |>.lt_or_eq with h | h
    · exact h
    · exact absurd h.symm hbk₀
  -- the normalization
  have hN : ∀ n, s (φ n) ^ 2 * ∑ k ∈ F, B n k * B n k = 1 := by
    intro n
    have h := (hS (ξs (φ n))).2.2.2.1
    simp_rw [hreal, ← Complex.ofReal_pow, intervalIntegral.integral_ofReal,
      integral_sum_sin_sq F _ hF0] at h
    have h' : ∑ k ∈ F, A (φ n) k ^ 2 * Real.pi = Real.pi := by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      field_simp at h
      exact_mod_cast h
    have e : ∑ k ∈ F, B n k * B n k =
        (∑ k ∈ F, A (φ n) k ^ 2 * Real.pi) / (Real.pi * s (φ n) ^ 2) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := (hs (φ n)).ne'
      simp only [B]; field_simp
    rw [e, h']
    have := (hs (φ n)).ne'
    field_simp
  set Ns := ∑ k ∈ F, b k * b k
  have hNs : Ns = b m ^ 2 := by simp only [Ns]; rw [hcol]; ring
  have hNpos : 0 < Ns := by rw [hNs]; positivity
  have hNl : Tendsto (fun n => ∑ k ∈ F, B n k * B n k) atTop (𝓝 Ns) :=
    tendsto_finsetSum F fun k hk => (hB k hk).mul (hB k hk)
  have es : ∀ n, s (φ n) = 1 / Real.sqrt (∑ k ∈ F, B n k * B n k) := by
    intro n
    have h := hN n
    have hsn := (hs (φ n)).ne'
    have : ∑ k ∈ F, B n k * B n k = (1 / s (φ n)) ^ 2 := by
      rw [div_pow, one_pow, eq_div_iff (pow_ne_zero 2 hsn)]; linear_combination h
    rw [this, Real.sqrt_sq (by have := hs (φ n); positivity)]; field_simp
  have hsl : Tendsto (fun n => s (φ n)) atTop (𝓝 (1 / Real.sqrt Ns)) := by
    simp_rw [es]
    exact tendsto_const_nhds.div hNl.sqrt (Real.sqrt_ne_zero'.mpr hNpos)
  have hval : ∀ n, inceS p m x (ξs (φ n)) =
      ((s (φ n) * ∑ k ∈ F, B n k * Real.sin (k * x) : ℝ) : ℂ) := by
    intro n
    rw [hreal, hdiv n (fun k => Real.sin (k * x)), mul_div_cancel₀ _ (hs (φ n)).ne']
  simp_rw [hval]
  refine (Complex.continuous_ofReal.tendsto _).comp ?_
  convert hsl.mul (hT (fun k => Real.sin (k * x))) using 2
  rw [hcol, hNs, Real.sqrt_sq hbpos.le]
  field_simp


/-- **Limits as `ξ → 0`** (DLMF 28.31.13), given the statements of `inceC_spec` and
`inceS_spec`. -/
theorem ince_tendsto_xi_zero_of_spec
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
    {p m : ℕ} (hm : m ≤ p) (hpm : m % 2 = p % 2) (x : ℝ) :
    (m = 0 → Tendsto (fun ξ : ℝ => inceC p 0 x ξ) (𝓝 0) (𝓝 (1 / Real.sqrt 2 : ℝ))) ∧
      (m ≠ 0 → Tendsto (fun ξ : ℝ => inceC p m x ξ) (𝓝 0) (𝓝 (Complex.cos (m * x)))) ∧
      (m ≠ 0 → Tendsto (fun ξ : ℝ => inceS p m x ξ) (𝓝 0) (𝓝 (Complex.sin (m * x)))) ∧
      Tendsto (fun ξ : ℝ => inceA p m ξ) (𝓝 0) (𝓝 ((m : ℝ) ^ 2)) ∧
      (m ≠ 0 → Tendsto (fun ξ : ℝ => inceB p m ξ) (𝓝 0) (𝓝 ((m : ℝ) ^ 2))) := by
  have hC' : ∀ ξ : ℝ, IsInceCosPoly p (fun z => inceC p m z ξ) ∧
      IsInceSolution ξ (inceA p m ξ) p (fun z => inceC p m z ξ) ∧
      zerosIco (fun z => inceC p m z ξ) = m ∧
      (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceC p m x ξ ^ 2 = 1 ∧
      0 < (inceC p m 0 ξ).re := fun ξ =>
    have h := hC hm hpm ξ
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  have hcos := fun ns (hns : Tendsto ns atTop (𝓝 0)) =>
    exists_subseq_tendsto_cos hC' (ξs := ns) hns
  have hClim : Tendsto (fun ξ : ℝ => inceC p m x ξ) (𝓝 0)
      (𝓝 ((Real.cos (m * x) / Real.sqrt (if m = 0 then 2 else 1) : ℝ) : ℂ)) :=
    tendsto_of_subseq_tendsto fun ns hns => by
      obtain ⟨φ, -, h⟩ := hcos ns hns; exact ⟨φ, h x⟩
  refine ⟨fun h0 => ?_, fun h0 => ?_, fun h0 => ?_,
    tendsto_of_subseq_tendsto fun ns hns => by
      obtain ⟨φ, h, -⟩ := hcos ns hns; exact ⟨φ, h⟩, fun h0 => ?_⟩
  · subst h0; simpa using hClim
  · simp only [h0, ite_false, Real.sqrt_one, div_one] at hClim
    simpa using hClim
  all_goals
    have hS' : ∀ ξ : ℝ, IsInceSinPoly p (fun z => inceS p m z ξ) ∧
        IsInceSolution ξ (inceB p m ξ) p (fun z => inceS p m z ξ) ∧
        zerosIco (fun z => inceS p m z ξ) = m ∧
        (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceS p m x ξ ^ 2 = 1 ∧
        0 < (deriv (fun z => inceS p m z ξ) 0).re := fun ξ =>
      have h := hS (Nat.one_le_iff_ne_zero.mpr h0) hm hpm ξ
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
    have hsin := fun ns (hns : Tendsto ns atTop (𝓝 0)) =>
      exists_subseq_tendsto_sin hS' (ξs := ns) hns
  · have := tendsto_of_subseq_tendsto (x := fun ξ : ℝ => inceS p m x ξ) fun ns hns => by
      obtain ⟨φ, -, h⟩ := hsin ns hns; exact ⟨φ, h x⟩
    simpa using this
  · exact tendsto_of_subseq_tendsto fun ns hns => by
      obtain ⟨φ, h, -⟩ := hsin ns hns; exact ⟨φ, h⟩

end DLMF.Mathieu
