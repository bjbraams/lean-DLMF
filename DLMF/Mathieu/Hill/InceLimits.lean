/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Hill.Basic
public import DLMF.Mathieu.Hill.InceSpecPredicates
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

* `ince_tendsto_xi_zero_of_spec`: DLMF 28.31.13, given the characterizations
  `IsInceCosSpec`, `IsInceSinSpec` of the Ince polynomials.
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


/-- The normalization 28.31.12 of a finite cosine sum, in terms of its coefficients:
`∑ a_k² w_k = 1` with `w_0 = 2` and `w_k = 1` otherwise. -/
private lemma sum_sq_mul_eq_one_of_normalized_cos {F : Finset ℕ} {a : ℕ → ℝ} {f : ℂ → ℂ}
    (hf : ∀ x : ℝ, f x = ((∑ k ∈ F, a k * Real.cos (k * x) : ℝ) : ℂ))
    (h : (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, f x ^ 2 = 1) :
    ∑ k ∈ F, a k ^ 2 * (if k = 0 then 2 else 1) = 1 := by
  have hp := Real.pi_pos
  simp_rw [hf, ← Complex.ofReal_pow, intervalIntegral.integral_ofReal,
    integral_sum_cos_sq] at h
  have h' : ∑ k ∈ F, a k ^ 2 * (if k = 0 then 2 * Real.pi else Real.pi) = Real.pi := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    field_simp at h
    exact_mod_cast h
  have e : ∀ k, a k ^ 2 * (if k = 0 then 2 * Real.pi else Real.pi) =
      Real.pi * (a k ^ 2 * if k = 0 then 2 else 1) := fun k => by split_ifs <;> ring
  simp_rw [e, ← Finset.mul_sum] at h'
  exact (mul_eq_left₀ hp.ne').mp h'

/-- The normalization 28.31.12 of a finite sine sum, in terms of its coefficients:
`∑ a_k² = 1`. -/
private lemma sum_sq_mul_eq_one_of_normalized_sin {F : Finset ℕ} (hF : 0 ∉ F) {a : ℕ → ℝ}
    {f : ℂ → ℂ} (hf : ∀ x : ℝ, f x = ((∑ k ∈ F, a k * Real.sin (k * x) : ℝ) : ℂ))
    (h : (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, f x ^ 2 = 1) :
    ∑ k ∈ F, a k ^ 2 * 1 = 1 := by
  have hp := Real.pi_pos
  simp_rw [hf, ← Complex.ofReal_pow, intervalIntegral.integral_ofReal,
    integral_sum_sin_sq F _ hF] at h
  have h' : ∑ k ∈ F, a k ^ 2 * Real.pi = Real.pi := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    field_simp at h
    exact_mod_cast h
  rw [← Finset.sum_mul, mul_comm] at h'
  simpa using (mul_eq_left₀ hp.ne').mp h'

/-- A finite sum `∑ a_k g_k` that is positive has a nonzero coefficient vector:
`∑ |a_k| > 0`. -/
private lemma sum_abs_pos_of_sum_mul_pos {F : Finset ℕ} {a g : ℕ → ℝ}
    (h : 0 < ∑ k ∈ F, a k * g k) : 0 < ∑ k ∈ F, |a k| := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun h0 => ?_
  have : ∀ k ∈ F, a k = 0 := fun k hk => abs_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).mp h0.symm k hk)
  rw [Finset.sum_eq_zero fun k hk => by rw [this k hk, zero_mul]] at h
  exact lt_irrefl _ h

/-- Coefficient vectors on `F`, scaled to unit `ℓ¹` norm, have a convergent subsequence; the
limit vector again has unit `ℓ¹` norm. -/
private lemma exists_subseq_tendsto_div_sum_abs (F : Finset ℕ) {A : ℕ → ℕ → ℝ}
    (hs : ∀ n, 0 < ∑ k ∈ F, |A n k|) :
    ∃ (φ : ℕ → ℕ) (b : ℕ → ℝ), StrictMono φ ∧
      (∀ k ∈ F, Tendsto (fun n => A (φ n) k / ∑ j ∈ F, |A (φ n) j|) atTop (𝓝 (b k))) ∧
      ∑ k ∈ F, |b k| = 1 := by
  classical
  set Bv : ℕ → (F → ℝ) := fun n k => A n k / ∑ j ∈ F, |A n j|
  have hBv : ∀ n, Bv n ∈ Metric.closedBall (0 : F → ℝ) 1 := by
    intro n; rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro k; rw [Real.norm_eq_abs, abs_div, abs_of_pos (hs n), div_le_one (hs n)]
    exact Finset.single_le_sum (f := fun k => |A n k|) (fun _ _ => abs_nonneg _) k.2
  obtain ⟨bv, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hBv
  set b : ℕ → ℝ := fun k => if h : k ∈ F then bv ⟨k, h⟩ else 0
  have hB : ∀ k ∈ F,
      Tendsto (fun n => A (φ n) k / ∑ j ∈ F, |A (φ n) j|) atTop (𝓝 (b k)) := by
    intro k hk
    have := tendsto_pi_nhds.mp hlim ⟨k, hk⟩
    simpa [b, hk, Bv, Function.comp_def] using this
  refine ⟨φ, b, hφ, hB, ?_⟩
  have h1 : ∀ n, ∑ k ∈ F, abs (A (φ n) k / ∑ j ∈ F, |A (φ n) j|) = 1 := by
    intro n; simp only [abs_div, abs_of_pos (hs _)]
    rw [← Finset.sum_div]; exact div_self (hs _).ne'
  have := tendsto_finsetSum F (fun k hk => (hB k hk).abs)
  simp only [h1] at this
  exact (tendsto_nhds_unique tendsto_const_nhds this).symm

/-- **Passing Ince's equation to the limit.** Let the coefficients `B n` tend to `b` with
`∑ |b_k| = 1`, where the functions `u_k` (`k ∈ F`) are linearly independent, and let
`∑ B n k k² u_k = r_n + η_n ∑ B n k u_k` with `r_n → 0` pointwise. Then `η_n` converges to some
`η₀` with `b_k (k² - η₀) = 0` for `k ∈ F`. -/
private lemma exists_tendsto_eigenvalue {F : Finset ℕ} {u : ℕ → ℝ → ℝ}
    (huniq : ∀ c : ℕ → ℝ, (∀ x, ∑ k ∈ F, c k * u k x = 0) → ∀ k ∈ F, c k = 0)
    {B : ℕ → ℕ → ℝ} {b : ℕ → ℝ} (hB : ∀ k ∈ F, Tendsto (fun n => B n k) atTop (𝓝 (b k)))
    (hb1 : ∑ k ∈ F, |b k| = 1) {η : ℕ → ℝ} {r : ℕ → ℝ → ℝ}
    (hr : ∀ x, Tendsto (fun n => r n x) atTop (𝓝 0))
    (hE : ∀ n x, ∑ k ∈ F, B n k * (k ^ 2 * u k x) = r n x + η n * ∑ k ∈ F, B n k * u k x) :
    ∃ η₀, Tendsto η atTop (𝓝 η₀) ∧ ∀ k ∈ F, b k * ((k : ℝ) ^ 2 - η₀) = 0 := by
  have hT : ∀ g : ℕ → ℝ, Tendsto (fun n => ∑ k ∈ F, B n k * g k) atTop
      (𝓝 (∑ k ∈ F, b k * g k)) := fun g =>
    tendsto_finsetSum F fun k hk => (hB k hk).mul_const _
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, ∑ k ∈ F, b k * u k x₀ ≠ 0 := by
    by_contra h; push Not at h
    rw [Finset.sum_eq_zero (fun k hk => by rw [huniq b h k hk, abs_zero])] at hb1
    exact zero_ne_one hb1
  set η₀ := (∑ k ∈ F, b k * (k ^ 2 * u k x₀)) / ∑ k ∈ F, b k * u k x₀
  have hη : Tendsto η atTop (𝓝 η₀) := by
    have hden := hT (fun k => u k x₀)
    have hlim := ((hT (fun k => k ^ 2 * u k x₀)).sub (hr x₀)).div hden hx₀
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [hden.eventually_ne hx₀] with n hn
    simp only [Pi.div_apply]
    rw [div_eq_iff hn, hE n x₀]; ring
  refine ⟨η₀, hη, huniq _ fun x => ?_⟩
  have e := tendsto_nhds_unique ((hT (fun k => k ^ 2 * u k x)).congr (fun n => hE n x))
    ((hr x).add (hη.mul (hT fun k => u k x)))
  rw [zero_add] at e
  have : ∑ k ∈ F, b k * ((k : ℝ) ^ 2 - η₀) * u k x =
      ∑ k ∈ F, b k * (k ^ 2 * u k x) - η₀ * ∑ k ∈ F, b k * u k x := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [this, e, sub_self]

/-- If `b_k (k² - η) = 0` for `k ∈ F` and `∑ |b_k| = 1`, then `b` is supported at a single
frequency `k₀ ∈ F` and `η = k₀²`. -/
private lemma exists_single_of_mul_sq_sub_eq_zero {F : Finset ℕ} {b : ℕ → ℝ} {η : ℝ}
    (hb1 : ∑ k ∈ F, |b k| = 1) (h : ∀ k ∈ F, b k * ((k : ℝ) ^ 2 - η) = 0) :
    ∃ k₀ ∈ F, b k₀ ≠ 0 ∧ η = (k₀ : ℝ) ^ 2 ∧ ∀ k ∈ F, k ≠ k₀ → b k = 0 := by
  obtain ⟨k₀, hk₀F, hbk₀⟩ : ∃ k ∈ F, b k ≠ 0 := by
    by_contra h0; push Not at h0
    rw [Finset.sum_eq_zero (fun k hk => by rw [h0 k hk, abs_zero])] at hb1
    exact zero_ne_one hb1
  have hη : η = (k₀ : ℝ) ^ 2 := by
    rcases mul_eq_zero.mp (h k₀ hk₀F) with h' | h'
    · exact absurd h' hbk₀
    · linarith
  refine ⟨k₀, hk₀F, hbk₀, hη, fun k hk hne => ?_⟩
  rcases mul_eq_zero.mp (h k hk) with h' | h'
  · exact h'
  · rw [hη, sub_eq_zero] at h'
    have h2 : k ^ 2 = k₀ ^ 2 := by exact_mod_cast h'
    exact absurd (Nat.pow_left_injective two_ne_zero h2) hne

/-- **The subsequence step.** Let `A n` be the coefficients of finite sums `∑ A n k u_k` over `F`,
with linearly independent `u_k`, satisfying Ince's equation in the form
`∑ A n k k² u_k = ξ_n (w ∑ A n k k v_k - q ∑ A n k u_k) + η_n ∑ A n k u_k` with `ξ_n → 0`.
Then along a subsequence the coefficient vectors scaled to unit `ℓ¹` norm converge to a vector
`b` supported at a single frequency `k₀`, and `η_n → k₀²`. -/
private lemma exists_subseq_tendsto_single {F : Finset ℕ} {u v : ℕ → ℝ → ℝ} {w q : ℝ → ℝ}
    (huniq : ∀ c : ℕ → ℝ, (∀ x, ∑ k ∈ F, c k * u k x = 0) → ∀ k ∈ F, c k = 0)
    {A : ℕ → ℕ → ℝ} (hs : ∀ n, 0 < ∑ k ∈ F, |A n k|) {ξ η : ℕ → ℝ}
    (hξ : Tendsto ξ atTop (𝓝 0))
    (hE : ∀ n x, ∑ k ∈ F, A n k * k ^ 2 * u k x =
      ξ n * (w x * ∑ k ∈ F, A n k * k * v k x - q x * ∑ k ∈ F, A n k * u k x) +
        η n * ∑ k ∈ F, A n k * u k x) :
    ∃ (φ : ℕ → ℕ) (b : ℕ → ℝ) (k₀ : ℕ), StrictMono φ ∧
      (∀ k ∈ F, Tendsto (fun n => A (φ n) k / ∑ j ∈ F, |A (φ n) j|) atTop (𝓝 (b k))) ∧
      k₀ ∈ F ∧ b k₀ ≠ 0 ∧ Tendsto (fun n => η (φ n)) atTop (𝓝 ((k₀ : ℝ) ^ 2)) ∧
      ∀ k ∈ F, k ≠ k₀ → b k = 0 := by
  obtain ⟨φ, b, hφ, hB, hb1⟩ := exists_subseq_tendsto_div_sum_abs F hs
  set B : ℕ → ℕ → ℝ := fun n k => A (φ n) k / ∑ j ∈ F, |A (φ n) j|
  have hdiv : ∀ n (g : ℕ → ℝ), ∑ k ∈ F, B n k * g k =
      (∑ k ∈ F, A (φ n) k * g k) / ∑ j ∈ F, |A (φ n) j| := by
    intro n g; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by simp only [B]; ring
  have hT : ∀ g : ℕ → ℝ, Tendsto (fun n => ∑ k ∈ F, B n k * g k) atTop
      (𝓝 (∑ k ∈ F, b k * g k)) := fun g =>
    tendsto_finsetSum F fun k hk => (hB k hk).mul_const _
  set r : ℕ → ℝ → ℝ := fun n x => ξ (φ n) *
    (w x * ∑ k ∈ F, B n k * (k * v k x) - q x * ∑ k ∈ F, B n k * u k x)
  have hr : ∀ x, Tendsto (fun n => r n x) atTop (𝓝 0) := fun x => by
    have := (hξ.comp hφ.tendsto_atTop).mul
      (((hT fun k => k * v k x).const_mul (w x)).sub ((hT fun k => u k x).const_mul (q x)))
    rw [zero_mul] at this
    exact this
  have hE' : ∀ n x, ∑ k ∈ F, B n k * (k ^ 2 * u k x) =
      r n x + η (φ n) * ∑ k ∈ F, B n k * u k x := by
    intro n x
    have hS := (hs (φ n)).ne'
    simp only [r]
    rw [hdiv n (fun k => k ^ 2 * u k x), hdiv n (fun k => k * v k x), hdiv n (fun k => u k x)]
    simp only [← mul_assoc]
    rw [hE (φ n) x]
    field_simp
  obtain ⟨η₀, hη, hcoef⟩ := exists_tendsto_eigenvalue huniq hB hb1 hr hE'
  obtain ⟨k₀, hk₀F, hbk₀, rfl, hbz⟩ := exists_single_of_mul_sq_sub_eq_zero hb1 hcoef
  exact ⟨φ, b, k₀, hφ, hB, hk₀F, hbk₀, hη, hbz⟩

/-- **Zero count of a perturbed mode.** If `b` is supported at `k₀ ∈ F` and
`∑ (k + 1) |B_k - b_k| < |b_{k₀}| / 4`, then `∑ B_k cos(kx - θπ)` has exactly `k₀` zeros in
`[0, π)` (`θ = 0`: cosine sums; `θ = ½`: sine sums, with `k₀ ≥ 1`). -/
private lemma ncard_zeros_sum_cos_sub_eq {F : Finset ℕ} {B b : ℕ → ℝ} {k₀ : ℕ} {θ : ℝ}
    (hθ : θ = 0 ∨ θ = 1 / 2) (hθk : θ = 1 / 2 → 1 ≤ k₀) (hk₀F : k₀ ∈ F)
    (hbz : ∀ k ∈ F, k ≠ k₀ → b k = 0)
    (hδ : ∑ k ∈ F, ((k : ℝ) + 1) * |B k - b k| < |b k₀| / 4) :
    {x | x ∈ Ico 0 Real.pi ∧ ∑ k ∈ F, B k * Real.cos (k * x - θ * Real.pi) = 0}.ncard =
      k₀ := by
  set δ := ∑ k ∈ F, ((k : ℝ) + 1) * |B k - b k|
  set G : ℝ → ℝ := fun x => ∑ k ∈ F, B k * Real.cos (k * x - θ * Real.pi)
  have hδn : ∀ g : ℕ → ℝ, (∀ k, |g k| ≤ (k : ℝ) + 1) →
      |∑ k ∈ F, B k * g k - b k₀ * g k₀| ≤ δ := by
    intro g hg
    rw [← Finset.sum_eq_single (f := fun k => b k * g k) k₀
      (fun k hk hne => by rw [hbz k hk hne, zero_mul])
      (fun h => absurd hk₀F h), ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [← sub_mul, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hg k) (abs_nonneg _)
  have h1 : ∀ x, |G x - b k₀ * Real.cos (k₀ * x - θ * Real.pi)| ≤ δ := fun x =>
    hδn (fun k => Real.cos (k * x - θ * Real.pi)) fun k => by
      have := Real.abs_cos_le_one (k * x - θ * Real.pi); linarith
  rcases Nat.eq_zero_or_pos k₀ with rfl | hpos
  · obtain rfl : θ = 0 := hθ.resolve_right fun h => by have := hθk h; omega
    have : {x | x ∈ Ico 0 Real.pi ∧ G x = 0} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun x ⟨_, hx⟩ => ?_
      have := h1 x
      simp only [CharP.cast_eq_zero, zero_mul, sub_zero, Real.cos_zero, mul_one, hx,
        zero_sub, abs_neg] at this
      linarith [abs_nonneg (b 0)]
    rw [this, Set.ncard_empty]
  have hg : ∀ x, HasDerivAt G (∑ k ∈ F, B k * -(k * Real.sin (k * x - θ * Real.pi))) x := by
    intro x
    refine HasDerivAt.fun_sum fun k _ => ?_
    have := ((((hasDerivAt_id' x).const_mul (k : ℝ)).sub_const (θ * Real.pi)).cos).const_mul
      (B k)
    convert this using 1; ring
  have h2 : ∀ x, |∑ k ∈ F, B k * -(k * Real.sin (k * x - θ * Real.pi)) +
      b k₀ * k₀ * Real.sin (k₀ * x - θ * Real.pi)| ≤ δ := by
    intro x
    have := hδn (fun k => -(k * Real.sin (k * x - θ * Real.pi))) fun k => by
      rw [abs_neg, abs_mul, Nat.abs_cast]
      have := Real.abs_sin_le_one (k * x - θ * Real.pi)
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    convert this using 2; ring
  have hend : θ = 1 / 2 → G 0 = 0 ∧ G Real.pi = 0 := by
    rintro rfl
    refine ⟨Finset.sum_eq_zero fun k _ => ?_, Finset.sum_eq_zero fun k _ => ?_⟩
    · rw [show (k : ℝ) * 0 - 1 / 2 * Real.pi = -(Real.pi / 2) by ring, Real.cos_neg,
        Real.cos_pi_div_two, mul_zero]
    · rw [show (k : ℝ) * Real.pi - 1 / 2 * Real.pi = k * Real.pi - Real.pi / 2 by ring,
        Real.cos_sub_pi_div_two, Real.sin_nat_mul_pi, mul_zero]
  exact ncard_zeros_eq hpos hθ (by linarith) hg h1 h2 hend

/-- Eventual zero count along convergent coefficients: if `B n → b` with `b` supported at
`k₀ ∈ F`, then eventually `∑ B n k cos(kx - θπ)` has exactly `k₀` zeros in `[0, π)`. -/
private lemma eventually_ncard_zeros_sum_cos_sub_eq {F : Finset ℕ} {B : ℕ → ℕ → ℝ}
    {b : ℕ → ℝ} {k₀ : ℕ} {θ : ℝ} (hθ : θ = 0 ∨ θ = 1 / 2) (hθk : θ = 1 / 2 → 1 ≤ k₀)
    (hk₀F : k₀ ∈ F) (hbk₀ : b k₀ ≠ 0) (hbz : ∀ k ∈ F, k ≠ k₀ → b k = 0)
    (hB : ∀ k ∈ F, Tendsto (fun n => B n k) atTop (𝓝 (b k))) :
    ∀ᶠ n in atTop, {x | x ∈ Ico 0 Real.pi ∧
      ∑ k ∈ F, B n k * Real.cos (k * x - θ * Real.pi) = 0}.ncard = k₀ := by
  have hδ : Tendsto (fun n => ∑ k ∈ F, ((k : ℝ) + 1) * |B n k - b k|) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum F
      (fun k hk => (((hB k hk).sub_const (b k)).abs).const_mul ((k : ℝ) + 1))
  have := abs_pos.mpr hbk₀
  filter_upwards [hδ.eventually (gt_mem_nhds (show 0 < |b k₀| / 4 by positivity))] with n hn
  exact ncard_zeros_sum_cos_sub_eq hθ hθk hk₀F hbz hn

/-- **The sign of the limit mode.** If `∑ A n k g_k > 0` for all `n`, the `ℓ¹`-normalized
coefficients converge to `b` supported at `k₀`, and `g_{k₀} > 0`, then `b_{k₀} > 0`. -/
private lemma pos_of_forall_sum_mul_pos {F : Finset ℕ} {A : ℕ → ℕ → ℝ}
    (hs : ∀ n, 0 < ∑ k ∈ F, |A n k|) {b : ℕ → ℝ} {k₀ : ℕ} (hk₀F : k₀ ∈ F) (hbk₀ : b k₀ ≠ 0)
    (hbz : ∀ k ∈ F, k ≠ k₀ → b k = 0)
    (hB : ∀ k ∈ F, Tendsto (fun n => A n k / ∑ j ∈ F, |A n j|) atTop (𝓝 (b k)))
    {g : ℕ → ℝ} (hg : 0 < g k₀) (hpos : ∀ n, 0 < ∑ k ∈ F, A n k * g k) : 0 < b k₀ := by
  have hT := tendsto_finsetSum F fun k hk => (hB k hk).mul_const (g k)
  rw [Finset.sum_eq_single k₀ (fun k hk hne => by rw [hbz k hk hne, zero_mul])
    (fun h => absurd hk₀F h)] at hT
  have hle := ge_of_tendsto' hT fun n => by
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    exact (div_pos (hpos n) (hs n)).le
  rcases lt_or_gt_of_ne hbk₀ with h | h
  · nlinarith
  · exact h

/-- **Fixing the scale by the normalization.** If the coefficients `A n` satisfy the Parseval
normalization `∑ A n k ² w_k = 1` with weights `w_k > 0`, and their `ℓ¹`-normalizations
converge to `b` supported at `m` with `b_m > 0`, then `∑ A n k u_k → u_m / √w_m`. -/
private lemma tendsto_sum_mul_of_parseval {F : Finset ℕ} {A : ℕ → ℕ → ℝ}
    (hs : ∀ n, 0 < ∑ k ∈ F, |A n k|) {b : ℕ → ℝ} {m : ℕ} (hmF : m ∈ F) (hbm : 0 < b m)
    (hbz : ∀ k ∈ F, k ≠ m → b k = 0)
    (hB : ∀ k ∈ F, Tendsto (fun n => A n k / ∑ j ∈ F, |A n j|) atTop (𝓝 (b k)))
    {w : ℕ → ℝ} (hw : ∀ k, 0 < w k) (hP : ∀ n, ∑ k ∈ F, A n k ^ 2 * w k = 1) (u : ℕ → ℝ) :
    Tendsto (fun n => ∑ k ∈ F, A n k * u k) atTop (𝓝 (u m / Real.sqrt (w m))) := by
  set S : ℕ → ℝ := fun n => ∑ k ∈ F, |A n k|
  set B : ℕ → ℕ → ℝ := fun n k => A n k / S n
  have hcol : ∀ g : ℕ → ℝ, ∑ k ∈ F, b k * g k = b m * g m := fun g =>
    Finset.sum_eq_single m (fun k hk hne => by rw [hbz k hk hne, zero_mul])
      (fun h => absurd hmF h)
  have hN : ∀ n, ∑ k ∈ F, B n k * (B n k * w k) = (1 / S n) ^ 2 := by
    intro n
    have : S n ≠ 0 := (hs n).ne'
    rw [div_pow, one_pow, ← hP n, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by simp only [B]; field_simp
  have hNl : Tendsto (fun n => ∑ k ∈ F, B n k * (B n k * w k)) atTop
      (𝓝 (b m * (b m * w m))) := by
    rw [← hcol (fun k => b k * w k)]
    exact tendsto_finsetSum F fun k hk => (hB k hk).mul ((hB k hk).mul_const _)
  have hpos : 0 < b m * (b m * w m) := by have := hw m; positivity
  have es : S = fun n => 1 / Real.sqrt (∑ k ∈ F, B n k * (B n k * w k)) := funext fun n => by
    rw [hN, Real.sqrt_sq (one_div_pos.mpr (hs n)).le, one_div_one_div]
  have hSl : Tendsto S atTop (𝓝 (1 / Real.sqrt (b m * (b m * w m)))) := by
    rw [es]; exact tendsto_const_nhds.div hNl.sqrt (Real.sqrt_ne_zero'.mpr hpos)
  have hval : ∀ n, ∑ k ∈ F, A n k * u k = S n * ∑ k ∈ F, B n k * u k := fun n => by
    rw [Finset.mul_sum]
    have : S n ≠ 0 := (hs n).ne'
    exact Finset.sum_congr rfl fun k _ => by simp only [B]; field_simp
  have hTu : Tendsto (fun n => ∑ k ∈ F, B n k * u k) atTop (𝓝 (b m * u m)) := by
    rw [← hcol u]; exact tendsto_finsetSum F fun k hk => (hB k hk).mul_const (u k)
  simp_rw [hval]
  convert hSl.mul hTu using 2
  rw [show b m * (b m * w m) = b m ^ 2 * w m by ring, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hbm.le]
  have := Real.sqrt_pos.mpr (hw m)
  field_simp

/-- The subsequence step for `a_p^m` and `C_p^m` as `ξ → 0`. -/
private lemma exists_subseq_tendsto_cos {p m : ℕ}
    (hC : ∀ ξ : ℝ, IsInceCosSpec p m ξ)
    {ξs : ℕ → ℝ} (hξ : Tendsto ξs atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, Tendsto (fun n => inceA p m (ξs (φ n))) atTop (𝓝 ((m : ℝ) ^ 2)) ∧
      ∀ x : ℝ, Tendsto (fun n => inceC p m x (ξs (φ n))) atTop
        (𝓝 ((Real.cos (m * x) / Real.sqrt (if m = 0 then 2 else 1) : ℝ) : ℂ)) := by
  classical
  set F := inceFrequencies p
  choose A hA using fun n => (hC (ξs n)).isPoly
  have hA : ∀ n z, inceC p m z (ξs n) = ∑ k ∈ F, (A n k : ℂ) * Complex.cos (k * z) :=
    fun n z => hA n z
  have hreal : ∀ n (x : ℝ),
      inceC p m x (ξs n) = ((∑ k ∈ F, A n k * Real.cos (k * x) : ℝ) : ℂ) := by
    intro n x; rw [hA n]; push_cast; rfl
  have hpos : ∀ n, 0 < ∑ k ∈ F, A n k * Real.cos (k * 0) := by
    intro n
    have h := (hC (ξs n)).pos
    have e := hreal n 0
    rw [Complex.ofReal_zero] at e
    rwa [e, Complex.ofReal_re] at h
  have hs := fun n => sum_abs_pos_of_sum_mul_pos (hpos n)
  obtain ⟨φ, b, k₀, -, hB, hk₀F, hbk₀, hη, hbz⟩ := exists_subseq_tendsto_single
    (u := fun k x => Real.cos (k * x)) (v := fun k x => Real.sin (k * x))
    (w := fun x => -Real.sin (2 * x)) (q := fun x => p * Real.cos (2 * x))
    (η := fun n => inceA p m (ξs n)) (fun c hc k hk => eq_zero_of_sum_cos hc hk) hs hξ
    fun n x => by
      linear_combination cos_sum_identity (hA n) (hC (ξs n)).isInceSolution x
  have hmk : m = k₀ := by
    obtain ⟨n, hn⟩ := (eventually_ncard_zeros_sum_cos_sub_eq (θ := 0) (Or.inl rfl)
      (by norm_num) hk₀F hbk₀ hbz hB).exists
    have hz := (hC (ξs (φ n))).zerosIco_eq
    rw [zerosIco_def] at hz
    rw [← hz, ← hn]
    congr 1; ext x
    refine and_congr_right fun _ => ?_
    simp only [hreal, Complex.ofReal_eq_zero, zero_mul, sub_zero, div_mul_eq_mul_div,
      ← Finset.sum_div, div_eq_zero_iff, (hs _).ne', or_false]
  subst hmk
  refine ⟨φ, hη, fun x => ?_⟩
  have hbpos := pos_of_forall_sum_mul_pos (fun n => hs (φ n)) hk₀F hbk₀ hbz hB
    (g := fun k => Real.cos (k * 0)) (by simp) fun n => hpos (φ n)
  have hP := fun n => sum_sq_mul_eq_one_of_normalized_cos
    (f := fun z => inceC p m z (ξs (φ n))) (hreal (φ n)) (hC (ξs (φ n))).normalized
  simp_rw [hreal]
  exact (Complex.continuous_ofReal.tendsto _).comp (tendsto_sum_mul_of_parseval
    (fun n => hs (φ n)) hk₀F hbpos hbz hB (fun k => by split_ifs <;> norm_num) hP
    (fun k => Real.cos (k * x)))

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
    (hS : ∀ ξ : ℝ, IsInceSinSpec p m ξ)
    {ξs : ℕ → ℝ} (hξ : Tendsto ξs atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, Tendsto (fun n => inceB p m (ξs (φ n))) atTop (𝓝 ((m : ℝ) ^ 2)) ∧
      ∀ x : ℝ, Tendsto (fun n => inceS p m x (ξs (φ n))) atTop
        (𝓝 ((Real.sin (m * x) : ℝ) : ℂ)) := by
  classical
  set F := (inceFrequencies p).erase 0
  have hF0 : 0 ∉ F := Finset.notMem_erase 0 _
  choose A hA using fun n => (hS (ξs n)).isPoly
  have hA : ∀ n z, inceS p m z (ξs n) = ∑ k ∈ F, (A n k : ℂ) * Complex.sin (k * z) := by
    intro n z
    rw [Finset.sum_erase _ (by simp)]
    exact hA n z
  have hreal : ∀ n (x : ℝ),
      inceS p m x (ξs n) = ((∑ k ∈ F, A n k * Real.sin (k * x) : ℝ) : ℂ) := by
    intro n x; rw [hA n]; push_cast; rfl
  have hpos : ∀ n, 0 < ∑ k ∈ F, A n k * k := by
    intro n
    have h := (hS (ξs n)).pos
    have hfe : (fun z => inceS p m z (ξs n)) =
        fun z => ∑ k ∈ F, (A n k : ℂ) * Complex.sin (k * z) := funext (hA n)
    have hd : HasDerivAt (fun z : ℂ => ∑ k ∈ F, (A n k : ℂ) * Complex.sin (k * z))
        (∑ k ∈ F, (A n k : ℂ) * (Complex.cos (k * 0) * (k * 1))) 0 :=
      HasDerivAt.fun_sum fun k _ =>
        (((hasDerivAt_id' (0 : ℂ)).const_mul (k : ℂ)).csin).const_mul (A n k : ℂ)
    rw [hfe, hd.deriv] at h
    simpa using h
  have hs := fun n => sum_abs_pos_of_sum_mul_pos (hpos n)
  obtain ⟨φ, b, k₀, -, hB, hk₀F, hbk₀, hη, hbz⟩ := exists_subseq_tendsto_single
    (u := fun k x => Real.sin (k * x)) (v := fun k x => Real.cos (k * x))
    (w := fun x => Real.sin (2 * x)) (q := fun x => p * Real.cos (2 * x))
    (η := fun n => inceB p m (ξs n))
    (fun c hc k hk => eq_zero_of_sum_sin hc hk fun h => hF0 (h ▸ hk)) hs hξ
    fun n x => by
      linear_combination sin_sum_identity (hA n) (hS (ξs n)).isInceSolution x
  have hk₀1 : 1 ≤ k₀ := Nat.one_le_iff_ne_zero.mpr fun h => hF0 (h ▸ hk₀F)
  have hmk : m = k₀ := by
    obtain ⟨n, hn⟩ := (eventually_ncard_zeros_sum_cos_sub_eq (θ := 1 / 2) (Or.inr rfl)
      (fun _ => hk₀1) hk₀F hbk₀ hbz hB).exists
    have hz := (hS (ξs (φ n))).zerosIco_eq
    rw [zerosIco_def] at hz
    rw [← hz, ← hn]
    congr 1; ext x
    refine and_congr_right fun _ => ?_
    have hcs : ∀ t : ℝ, Real.cos (t - 1 / 2 * Real.pi) = Real.sin t := fun t => by
      rw [← Real.cos_sub_pi_div_two]; ring_nf
    simp only [hcs]
    simp only [hreal, Complex.ofReal_eq_zero, div_mul_eq_mul_div, ← Finset.sum_div,
      div_eq_zero_iff, (hs _).ne', or_false]
  subst hmk
  refine ⟨φ, hη, fun x => ?_⟩
  have hbpos := pos_of_forall_sum_mul_pos (fun n => hs (φ n)) hk₀F hbk₀ hbz hB
    (g := fun k => (k : ℝ)) (by exact_mod_cast hk₀1) fun n => hpos (φ n)
  have hP := fun n =>
    sum_sq_mul_eq_one_of_normalized_sin hF0
    (f := fun z => inceS p m z (ξs (φ n))) (hreal (φ n)) (hS (ξs (φ n))).normalized
  have := tendsto_sum_mul_of_parseval (fun n => hs (φ n)) hk₀F hbpos hbz hB
    (w := fun _ => 1) (fun _ => one_pos) hP (fun k => Real.sin (k * x))
  rw [Real.sqrt_one, div_one] at this
  simp_rw [hreal]
  exact (Complex.continuous_ofReal.tendsto _).comp this


/-- **Limits as `ξ → 0`** (DLMF 28.31.13), given the characterizations
`IsInceCosSpec`, `IsInceSinSpec` of all admissible Ince polynomials. -/
theorem ince_tendsto_xi_zero_of_spec
    (hC : ∀ {p m : ℕ}, m ≤ p → m % 2 = p % 2 → ∀ ξ : ℝ, IsInceCosSpec p m ξ)
    (hS : ∀ {p m : ℕ}, 1 ≤ m → m ≤ p → m % 2 = p % 2 → ∀ ξ : ℝ, IsInceSinSpec p m ξ)
    {p m : ℕ} (hm : m ≤ p) (hpm : m % 2 = p % 2) (x : ℝ) :
    (m = 0 → Tendsto (fun ξ : ℝ => inceC p 0 x ξ) (𝓝 0) (𝓝 (1 / Real.sqrt 2 : ℝ))) ∧
      (m ≠ 0 → Tendsto (fun ξ : ℝ => inceC p m x ξ) (𝓝 0) (𝓝 (Complex.cos (m * x)))) ∧
      (m ≠ 0 → Tendsto (fun ξ : ℝ => inceS p m x ξ) (𝓝 0) (𝓝 (Complex.sin (m * x)))) ∧
      Tendsto (fun ξ : ℝ => inceA p m ξ) (𝓝 0) (𝓝 ((m : ℝ) ^ 2)) ∧
      (m ≠ 0 → Tendsto (fun ξ : ℝ => inceB p m ξ) (𝓝 0) (𝓝 ((m : ℝ) ^ 2))) := by
  have hcos := fun ns (hns : Tendsto ns atTop (𝓝 0)) =>
    exists_subseq_tendsto_cos (fun ξ => hC hm hpm ξ) (ξs := ns) hns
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
    have hsin := fun ns (hns : Tendsto ns atTop (𝓝 0)) =>
      exists_subseq_tendsto_sin (fun ξ => hS (Nat.one_le_iff_ne_zero.mpr h0) hm hpm ξ)
        (ξs := ns) hns
  · have := tendsto_of_subseq_tendsto (x := fun ξ : ℝ => inceS p m x ξ) fun ns hns => by
      obtain ⟨φ, -, h⟩ := hsin ns hns; exact ⟨φ, h x⟩
    simpa using this
  · exact tendsto_of_subseq_tendsto fun ns hns => by
      obtain ⟨φ, h, -⟩ := hsin ns hns; exact ⟨φ, h⟩

end DLMF.Mathieu
