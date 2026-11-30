/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.Zeta.HurwitzContinuation
import DLMF.Zeta.DirichletTest
public import DLMFMathlib.Analysis.EulerMaclaurin
public import DLMF.Zeta.Basic.Hurwitz
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.Binomial
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import DLMF.Zeta.Basic.LerchContinuation
import DLMF.Zeta.Basic.HurwitzProperties
import Mathlib.MeasureTheory.Function.Floor

/-!
# Hurwitz zeta series and continuation

The continuation of the Hurwitz zeta function `ζ(s, a)` for complex `a` (DLMF §25.11(i)), its
defining series and recurrences (DLMF 25.11.1–25.11.4), the Euler–Maclaurin representations
(DLMF 25.11.5–25.11.7), and the alternating, Fourier and Taylor series
(DLMF 25.11.8–25.11.10).

## Main definitions

* `hurwitzEMSeq`: the Euler–Maclaurin sequence whose limit defines `hurwitzZetaComplex`.

## Main results

* `tendsto_hurwitzZetaComplex`, `tendsto_hurwitzZetaComplex'`: the defining limit exists (DLMF
  §25.11(i)).
* `differentiableAt_hurwitzZetaComplex`, `hurwitzZetaComplex_residue_one`,
  `differentiableOn_hurwitzZetaComplex_param`: holomorphy in `s ≠ 1`, the simple pole with
  residue `1`, and analyticity in `a` on `Re a > 0`.
* `hasSum_hurwitzZetaComplex`, `hasSum_hurwitzZetaComplex'`: the defining series DLMF 25.11.1.
* `hurwitzZetaComplex_one`: DLMF 25.11.2, `ζ(s, 1) = ζ(s)`.
* `hurwitzZetaComplex_eq_add_one`, `hurwitzZetaComplex_eq_add_nat`: DLMF 25.11.3–25.11.4.
* `hurwitzZetaComplex_eulerMaclaurin_one`, `hurwitzZetaComplex_eulerMaclaurin_two`,
  `hurwitzZetaComplex_eulerMaclaurin`, `hurwitzZetaComplex_eulerMaclaurin'`: DLMF 25.11.5–25.11.7.
* `hurwitzZeta_half_eq_add_alternating`: DLMF 25.11.8.
* `hurwitzZeta_one_sub_fourier`: Hurwitz's Fourier series, DLMF 25.11.9.
* `hasSum_hurwitzZetaComplex_taylor`: the Taylor series in `a` about `1`, DLMF 25.11.10
  (corrected statement).

## Implementation notes

The Taylor expansion uses Mathlib's `Complex.hasSum_taylorSeries_on_ball` together with the
iterated parameter derivative formula `iteratedDeriv_hurwitzZetaComplex_param`. The
conventions for the two Hurwitz zeta functions are described in `DLMF.Zeta.Hurwitz`.
-/

public section

open Complex Filter Set MeasureTheory HurwitzZeta

open scoped Nat Real Topology

noncomputable section

namespace DLMF.Zeta


open DLMF.Hypergeometric (pochhammer)

/-- The Euler–Maclaurin sequence whose limit defines `hurwitzZetaComplex s z`. -/
@[expose]
def hurwitzEMSeq (s z : ℂ) (N : ℕ) : ℂ :=
  (∑ n ∈ Finset.range N, (z + n) ^ (-s)) + (z + N) ^ (1 - s) / (s - 1) + (z + N) ^ (-s) / 2 +
    ∑ k ∈ Finset.range (⌈(1 - s.re) / 2⌉₊ + 1),
      (bernoulli (2 * k + 2) : ℂ) / (2 * k + 2).factorial * pochhammer s (2 * k + 1) *
        (z + N) ^ (-s - (2 * k + 1))

/-- The defining formula of `hurwitzEMSeq`. -/
theorem hurwitzEMSeq_def (s z : ℂ) (N : ℕ) :
    hurwitzEMSeq s z N =
    (∑ n ∈ Finset.range N, (z + n) ^ (-s)) + (z + N) ^ (1 - s) / (s - 1) + (z + N) ^ (-s) / 2 +
        ∑ k ∈ Finset.range (⌈(1 - s.re) / 2⌉₊ + 1),
          (bernoulli (2 * k + 2) : ℂ) / (2 * k + 2).factorial * pochhammer s (2 * k + 1) *
            (z + N) ^ (-s - (2 * k + 1)) :=
  rfl

/-- `ζ(s, z)` is the limit (`limUnder`) of the Euler–Maclaurin sequence `hurwitzEMSeq s z`. -/
lemma hurwitzZetaComplex_eq_limUnder_hurwitzEMSeq (s z : ℂ) :
    hurwitzZetaComplex s z = limUnder atTop (hurwitzEMSeq s z) := rfl

/-- Shifting the Euler–Maclaurin sequence: `E_{N+1}(z) = z^{-s} + E_N(z+1)`. -/
private lemma hurwitzEMSeq_succ (s z : ℂ) (N : ℕ) :
    hurwitzEMSeq s z (N + 1) = z ^ (-s) + hurwitzEMSeq s (z + 1) N := by
  unfold hurwitzEMSeq
  rw [Finset.sum_range_succ']
  have h1 : z + ((N + 1 : ℕ) : ℂ) = z + 1 + (N : ℂ) := by push_cast; ring
  have h2 : ∀ n : ℕ, z + ((n + 1 : ℕ) : ℂ) = z + 1 + (n : ℂ) := fun n => by push_cast; ring
  simp only [h1, h2, Nat.cast_zero, add_zero]
  ring

/-- `(z + N)^w → 0` as `N → ∞`, for `Re w < 0`. -/
private lemma tendsto_add_natCast_cpow_of_re_neg (z : ℂ) {w : ℂ} (hw : w.re < 0) :
    Tendsto (fun N : ℕ => (z + N) ^ w) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => ‖z + N‖) atTop atTop := by
    refine tendsto_atTop_mono (fun N => ?_)
      (tendsto_atTop_add_const_right _ (-‖z‖) tendsto_natCast_atTop_atTop)
    have := norm_sub_norm_le (N : ℂ) (-z)
    simp only [Complex.norm_natCast, norm_neg, sub_neg_eq_add] at this
    rw [add_comm z]; linarith
  have h2 : Tendsto (fun N : ℕ => ‖z + N‖ ^ w.re) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (y := -w.re) (by linarith)).comp h1
    simpa [Function.comp_def] using this
  refine squeeze_zero_norm (fun N => ?_) (by simpa using h2.mul_const (Real.exp (π * |w.im|)))
  refine (norm_cpow_le _ _).trans ?_
  rw [div_eq_mul_inv, ← Real.exp_neg]
  gcongr
  have harg := abs_arg_le_pi (z + N)
  calc -(arg (z + N) * w.im) ≤ |arg (z + N)| * |w.im| := by
        rw [← abs_mul]; exact neg_le_abs _
    _ ≤ π * |w.im| := by gcongr

/-- For `Re s > 1` the Euler–Maclaurin sequence converges to the sum of the series. -/
private lemma tendsto_hurwitzEMSeq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) (a : ℂ) :
    Tendsto (hurwitzEMSeq s a) atTop (𝓝 (∑' n : ℕ, 1 / (a + n) ^ s)) := by
  have hsum := summable_one_div_add_natCast_cpow hs a
  have hP : Tendsto (fun N => ∑ n ∈ Finset.range N, (a + n) ^ (-s)) atTop
      (𝓝 (∑' n : ℕ, 1 / (a + n) ^ s)) := by
    have := hsum.hasSum.tendsto_sum_nat
    simpa only [cpow_neg, one_div] using this
  have h1 : Tendsto (fun N : ℕ => (a + N) ^ (1 - s) / (s - 1)) atTop (𝓝 0) := by
    simpa using (tendsto_add_natCast_cpow_of_re_neg a (w := 1 - s) (by simp; linarith)).div_const
        (s - 1)
  have h2 : Tendsto (fun N : ℕ => (a + N) ^ (-s) / 2) atTop (𝓝 0) := by
    simpa using (tendsto_add_natCast_cpow_of_re_neg a (w := -s) (by simp; linarith)).div_const 2
  have h3 : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (⌈(1 - s.re) / 2⌉₊ + 1),
      (bernoulli (2 * k + 2) : ℂ) / (2 * k + 2).factorial * pochhammer s (2 * k + 1) *
        (a + N) ^ (-s - (2 * k + 1))) atTop (𝓝 0) := by
    rw [show (0 : ℂ) = ∑ k ∈ Finset.range (⌈(1 - s.re) / 2⌉₊ + 1), 0 by simp]
    refine tendsto_finsetSum _ fun k _ => ?_
    simpa using (tendsto_add_natCast_cpow_of_re_neg a (w := -s - (2 * k + 1))
      (by simp; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])).const_mul _
  have := ((hP.add h1).add h2).add h3
  simp only [add_zero] at this
  exact this

/-- **Continuation of `ζ(s, a)`** (DLMF §25.11(i), first paragraph after 25.11.1): for `s ≠ 1` and
`a ≠ 0, -1, -2, …` the Euler–Maclaurin limit defining `hurwitzZetaComplex s a` exists. This is
stronger than DLMF, which assumes `a ≠ 0, -1, -2, …`. -/
@[dlmf 25.11.i]
theorem tendsto_hurwitzZetaComplex' {s a : ℂ} (hs : s ≠ 1) :
    Tendsto (hurwitzEMSeq s a) atTop (𝓝 (hurwitzZetaComplex s a)) := by
  have h : hurwitzEMSeq s a = eulerMaclaurinSeq (⌈(1 - s.re) / 2⌉₊ + 1) s a := by
    funext N
    unfold hurwitzEMSeq eulerMaclaurinSeq eulerMaclaurinTail eulerMaclaurinCoeff
    ring
  rw [h]
  refine tendsto_eulerMaclaurinSeq_hurwitzZetaComplex hs ?_
  have := Nat.le_ceil ((1 - s.re) / 2)
  push_cast; linarith

/-- **Continuation of `ζ(s, a)`** (DLMF §25.11(i), first paragraph after 25.11.1): for `s ≠ 1` and
`a ≠ 0, -1, -2, …` the Euler–Maclaurin limit defining `hurwitzZetaComplex s a` exists. -/
@[dlmf 25.11.i]
theorem tendsto_hurwitzZetaComplex {s a : ℂ} (hs : s ≠ 1) (_ha : ∀ m : ℕ, a ≠ -m) :
    Tendsto (hurwitzEMSeq s a) atTop (𝓝 (hurwitzZetaComplex s a)) :=
  tendsto_hurwitzZetaComplex' hs

/-- **Meromorphy in `s`** (DLMF §25.11(i)): for `a ≠ 0, -1, -2, …`, `ζ(s, a)` is holomorphic in `s`
on `ℂ \ {1}`. -/
@[dlmf 25.11.i]
theorem differentiableAt_hurwitzZetaComplex {s a : ℂ} (hs : s ≠ 1) (ha : ∀ m : ℕ, a ≠ -m) :
    DifferentiableAt ℂ (fun t => hurwitzZetaComplex t a) s :=
  differentiableAt_hurwitzZetaComplex_of_add_natCast_ne_zero' hs fun n h => ha n
      (by linear_combination h)

/-- **The pole at `s = 1`** (DLMF §25.11(i)): a simple pole with residue `1`. -/
@[dlmf 25.11.i]
theorem hurwitzZetaComplex_residue_one {a : ℂ} (ha : ∀ m : ℕ, a ≠ -m) :
    Tendsto (fun s => (s - 1) * hurwitzZetaComplex s a) (𝓝[≠] 1) (𝓝 1) :=
  tendsto_sub_one_mul_hurwitzZetaComplex fun n h => ha n (by linear_combination h)

/-- **Analyticity in `a`** (DLMF §25.11(i)): for fixed `s ≠ 1`, `ζ(s, a)` is analytic in the
half-plane `Re a > 0`. -/
@[dlmf 25.11.i]
theorem differentiableOn_hurwitzZetaComplex_param {s : ℂ} (hs : s ≠ 1) :
    DifferentiableOn ℂ (hurwitzZetaComplex s) {a | 0 < a.re} :=
  differentiableOn_hurwitzZetaComplex_param' hs

/-- **Defining series** (DLMF 25.11.1) for complex `a ≠ 0, -1, -2, …` and `Re s > 1`, principal
powers. (Mathlib's real-parameter case `0 ≤ a ≤ 1` is
`HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re`.) This is stronger than DLMF, which assumes
`a ≠ 0, -1, -2, …`. -/
@[dlmf 25.11.E1]
theorem hasSum_hurwitzZetaComplex' {s a : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => 1 / (n + a) ^ s) (hurwitzZetaComplex s a) := by
  rw [hurwitzZetaComplex_eq_limUnder_hurwitzEMSeq,
      (tendsto_hurwitzEMSeq_of_one_lt_re hs a).limUnder_eq]
  simp_rw [add_comm (_ : ℂ) a]
  exact (summable_one_div_add_natCast_cpow hs a).hasSum

/-- **Defining series** (DLMF 25.11.1) for complex `a ≠ 0, -1, -2, …` and `Re s > 1`, principal
powers. (Mathlib's real-parameter case `0 ≤ a ≤ 1` is
`HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re`.) -/
@[dlmf 25.11.E1]
theorem hasSum_hurwitzZetaComplex {s a : ℂ} (hs : 1 < s.re) (_ha : ∀ m : ℕ, a ≠ -m) :
    HasSum (fun n : ℕ => 1 / (n + a) ^ s) (hurwitzZetaComplex s a) :=
  hasSum_hurwitzZetaComplex' hs

/-- **`ζ(s, 1) = ζ(s)`** (DLMF 25.11.2) for `s ≠ 1`, for the complex-parameter function (from the
bridge to Mathlib). -/
@[dlmf 25.11.E2]
theorem hurwitzZetaComplex_one {s : ℂ} (hs : s ≠ 1) :
    hurwitzZetaComplex s 1 = riemannZeta s := by
  have h := hurwitzZetaComplex_eq_hurwitzZeta (x := 1) one_pos le_rfl hs
  rw [Complex.ofReal_one] at h
  rw [h, AddCircle.coe_period, hurwitzZeta_zero]

/-- **Recurrence** `ζ(s, a) = ζ(s, a + 1) + a^{-s}` (DLMF 25.11.3), `s ≠ 1`, `a ≠ 0, -1, -2, …`. -/
@[dlmf 25.11.E3]
theorem hurwitzZetaComplex_eq_add_one {s a : ℂ} (hs : s ≠ 1) (ha : ∀ m : ℕ, a ≠ -m) :
    hurwitzZetaComplex s a = hurwitzZetaComplex s (a + 1) + a ^ (-s) := by
  have ha1 : ∀ m : ℕ, a + 1 ≠ -m := fun m h => ha (m + 1) (by push_cast; linear_combination h)
  have h1 := (tendsto_add_atTop_iff_nat 1).mpr (tendsto_hurwitzZetaComplex hs ha)
  have h2 := ((tendsto_hurwitzZetaComplex hs ha1).const_add (a ^ (-s)))
  simp_rw [← hurwitzEMSeq_succ] at h2
  rw [tendsto_nhds_unique h1 h2, add_comm]

/-- **Recurrence** `ζ(s, a) = ζ(s, a + m) + ∑_{n=0}^{m-1} (n + a)^{-s}` (DLMF 25.11.4), `s ≠ 1`,
`a ≠ 0, -1, -2, …` (valid also for `m = 0`). -/
@[dlmf 25.11.E4]
theorem hurwitzZetaComplex_eq_add_nat {s a : ℂ} (hs : s ≠ 1) (ha : ∀ m : ℕ, a ≠ -m) (m : ℕ) :
    hurwitzZetaComplex s a =
      hurwitzZetaComplex s (a + m) + ∑ n ∈ Finset.range m, 1 / ((n : ℂ) + a) ^ s := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ham : ∀ j : ℕ, a + m ≠ -j := fun j h => ha (j + m) (by push_cast; linear_combination h)
    rw [ih, hurwitzZetaComplex_eq_add_one hs ham, Finset.sum_range_succ, cpow_neg, one_div]
    push_cast
    ring_nf

/-! ### §25.11(iii) Representations by the Euler–Maclaurin formula -/

/-- The tail of the Euler–Maclaurin sequence as a convergent series of increments. -/
private lemma hasSum_eulerMaclaurinIncrement {M : ℕ} {s : ℂ} (hs : s ≠ 1) (hM : 0 < s.re + 2 * M)
    (z : ℂ) (N₀ : ℕ) :
    HasSum (fun m : ℕ => eulerMaclaurinIncrement M s (z + (N₀ + m : ℕ)))
      (hurwitzZetaComplex s z - eulerMaclaurinSeq M s z N₀) := by
  have hK : ∀ q ∈ ({(s, z)} : Set (ℂ × ℂ)), ‖q.1‖ ≤ max ‖s‖ ‖z‖ ∧ ‖q.2‖ ≤ max ‖s‖ ‖z‖ ∧
      s.re ≤ q.1.re ∧ q.1 ≠ 1 := by
    intro q hq
    rw [Set.mem_singleton_iff] at hq
    subst hq
    exact ⟨le_max_left _ _, le_max_right _ _, le_rfl, hs⟩
  obtain ⟨u, hu, -, hb⟩ := exists_summable_bound_eulerMaclaurinIncrement
      (le_max_of_le_left (norm_nonneg _)) hM hK
  set c := ⌈max ‖s‖ ‖z‖⌉₊ + 1
  set f : ℕ → ℂ := fun m => eulerMaclaurinIncrement M s (z + m)
  have h1 : Summable fun m => f (m + c) :=
    Summable.of_norm_bounded hu fun m => by
      simpa [f, add_comm] using hb m (s, z) rfl
  have h2 : Summable f := (summable_nat_add_iff c).mp h1
  have h3 : Summable fun m => f (m + N₀) := (summable_nat_add_iff N₀).mpr h2
  have h3' : Summable fun m : ℕ => eulerMaclaurinIncrement M s (z + (N₀ + m : ℕ)) := by
    refine h3.congr fun m => ?_
    simp only [f]; push_cast; ring_nf
  rw [h3'.hasSum_iff_tendsto_nat]
  have hT : Tendsto (fun N : ℕ => N₀ + N) atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_add_left N _) tendsto_id
  have := ((tendsto_eulerMaclaurinSeq_hurwitzZetaComplex (z := z) hs hM).comp hT).sub_const
    (eulerMaclaurinSeq M s z N₀)
  refine this.congr fun N => ?_
  simp only [Function.comp_apply, eulerMaclaurinSeq_add]
  ring

/-- The Euler–Maclaurin increment at a real point as an integral against `B̃_{2M+1}`. -/
private lemma eulerMaclaurinIncrement_eq_integral (M : ℕ) {s : ℂ} (hs : s ≠ 1) {a : ℝ} (ha : 0 < a)
    (k : ℕ) :
    eulerMaclaurinIncrement M s ((a : ℂ) + k) = -(pochhammer s (2 * M + 1) / (2 * M + 1 : ℕ)!) *
      ∫ x in (k : ℝ)..(k + 1), ((periodicBernoulli (2 * M + 1) x : ℝ) : ℂ) /
        (((x + a : ℝ)) : ℂ) ^ (s + (2 * M + 1 : ℕ)) := by
  have hw : 0 < ((a : ℂ) + k).re := by simp; positivity
  rw [eulerMaclaurinIncrement, cpow_add_eulerMaclaurinTail_sub_eq_integral hs hw M]
  congr 1
  have hsub := intervalIntegral.integral_comp_add_right (a := 0) (b := 1)
    (fun x : ℝ => ((periodicBernoulli (2 * M + 1) x : ℝ) : ℂ) /
      (((x + a : ℝ)) : ℂ) ^ (s + (2 * M + 1 : ℕ))) (k : ℝ)
  simp only [zero_add] at hsub
  rw [show (k : ℝ) + 1 = 1 + k by ring, ← hsub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (1 : ℝ)] with t ht htI
  rw [uIoc_of_le zero_le_one] at htI
  have hfr : Int.fract (t + k) = t := by
    rw [Int.fract_add_natCast, Int.fract_eq_self.mpr ⟨htI.1.le, lt_of_le_of_ne htI.2 ht⟩]
  have hpos : 0 < t + k + a := by
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith [htI.1]
  rw [periodicBernoulli, hfr, div_eq_mul_inv, ← cpow_neg, mul_comm]
  congr 2
  · push_cast; ring
  · ring

/-- Splitting an integral over `(N₀, ∞)` into unit intervals. -/
private lemma hasSum_intervalIntegral_unit_Ioi {g : ℝ → ℂ} {N₀ : ℕ}
    (hg : IntegrableOn g (Ioi (N₀ : ℝ))) :
    HasSum (fun m : ℕ => ∫ x in ((N₀ + m : ℕ) : ℝ)..((N₀ + m : ℕ) + 1), g x)
      (∫ x in Ioi (N₀ : ℝ), g x) := by
  have hU : (⋃ m : ℕ, Ioc ((N₀ + m : ℕ) : ℝ) ((N₀ + m : ℕ) + 1)) = Ioi (N₀ : ℝ) := by
    ext x
    simp only [mem_iUnion, mem_Ioc, mem_Ioi]
    constructor
    · rintro ⟨m, h1, -⟩
      have : (N₀ : ℝ) ≤ ((N₀ + m : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right N₀ m
      linarith
    · intro hx
      refine ⟨⌈x - N₀⌉₊ - 1, ?_, ?_⟩
      · have h1 : 1 ≤ ⌈x - N₀⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
          rw [Ne, Nat.ceil_eq_zero, not_le]; linarith)
        have h2 := Nat.ceil_lt_add_one (show 0 ≤ x - N₀ by linarith)
        rw [Nat.cast_add, Nat.cast_sub h1]
        push_cast
        linarith
      · have h1 : 1 ≤ ⌈x - N₀⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
          rw [Ne, Nat.ceil_eq_zero, not_le]; linarith)
        have h2 := Nat.le_ceil (x - N₀)
        rw [Nat.cast_add, Nat.cast_sub h1]
        push_cast
        linarith
  have hd : Pairwise
      (Function.onFun Disjoint fun m : ℕ => Ioc ((N₀ + m : ℕ) : ℝ) ((N₀ + m : ℕ) + 1)) := by
    intro m m' hmm'
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨h1, h2⟩ ⟨h3, h4⟩
    push_cast at h1 h2 h3 h4
    have h5 : (m : ℝ) < m' + 1 := by linarith
    have h6 : (m' : ℝ) < m + 1 := by linarith
    have : m < m' + 1 := by exact_mod_cast h5
    have : m' < m + 1 := by exact_mod_cast h6
    exact hmm' (by omega)
  have := hasSum_integral_iUnion (fun m => measurableSet_Ioc) hd (hU ▸ hg)
  rw [hU] at this
  refine this.congr_fun fun m => ?_
  rw [intervalIntegral.integral_of_le (by linarith)]

/-- Integrability of `B̃_p(x)/(x+a)^w` on `(c, ∞)` for `Re w > 1`, `a ≥ 0`, `c > 0`. -/
private lemma integrableOn_periodicBernoulli_div_add_cpow (p : ℕ) {w : ℂ} (hw : 1 < w.re) {a c : ℝ}
    (ha : 0 ≤ a) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => ((periodicBernoulli p x : ℝ) : ℂ) / (((x + a : ℝ)) : ℂ) ^ w)
      (Ioi c) := by
  obtain ⟨B, hB⟩ : ∃ B, ∀ y ∈ Icc (0 : ℝ) 1, ‖bernoulliFun p y‖ ≤ B :=
    IsCompact.exists_bound_of_continuousOn isCompact_Icc (continuous_bernoulliFun p).continuousOn
  have hint : IntegrableOn (fun x : ℝ => B * x ^ (-w.re)) (Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hc).const_mul B
  refine hint.mono' ?_ ?_
  · refine (Measurable.aestronglyMeasurable ?_)
    refine Measurable.div (Complex.measurable_ofReal.comp (measurable_periodicBernoulli p)) ?_
    exact (Complex.measurable_ofReal.comp (measurable_id.add_const a)).pow_const w
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := lt_trans hc hx
    have hxa : 0 < x + a := by linarith
    rw [norm_div, Complex.norm_real, norm_cpow_eq_rpow_re_of_pos hxa, div_eq_mul_inv,
      ← Real.rpow_neg hxa.le]
    refine mul_le_mul (hB _ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩)
      (Real.rpow_le_rpow_of_nonpos hx0 (by linarith) (by linarith)) (by positivity)
      ((norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩))

/-- `C(s + n - 1, n) = (s)_n / n!`. -/
private lemma ringChoose_add_sub_one_eq_pochhammer_div_factorial (s : ℂ) (n : ℕ) :
    Ring.choose (s + n - 1) n = pochhammer s n / n ! := by
  have hf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [Ring.choose, show s + n - 1 - n + 1 = s by ring, eq_div_iff hf, mul_comm,
    ← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval]

/-- Integrability of `f(x)/(x+a)^w` on `(c, ∞)` for bounded measurable real `f`, `Re w > 1`,
`a > 0`, `c ≥ 0`. -/
lemma integrableOn_bdd_div_add_cpow {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) {w : ℂ} (hw : 1 < w.re) {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    IntegrableOn (fun x : ℝ => ((f x : ℝ) : ℂ) / (((x + a : ℝ)) : ℂ) ^ w) (Ioi c) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hmeas : Measurable fun x : ℝ => ((f x : ℝ) : ℂ) / (((x + a : ℝ)) : ℂ) ^ w :=
    (Complex.measurable_ofReal.comp hf).div
      ((Complex.measurable_ofReal.comp (measurable_id.add_const a)).pow_const w)
  have hnorm : ∀ x, c ≤ x → ‖((f x : ℝ) : ℂ) / (((x + a : ℝ)) : ℂ) ^ w‖ ≤
      B * (x + a) ^ (-w.re) := by
    intro x hx
    have hxa : 0 < x + a := by linarith
    rw [norm_div, Complex.norm_real, norm_cpow_eq_rpow_re_of_pos hxa, div_eq_mul_inv,
      ← Real.rpow_neg hxa.le, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hB x) (by positivity)
  have hIoc : IntegrableOn (fun x : ℝ => ((f x : ℝ) : ℂ) / (((x + a : ℝ)) : ℂ) ^ w)
      (Ioc c (c + 1)) := by
    refine IntegrableOn.of_bound measure_Ioc_lt_top hmeas.aestronglyMeasurable
      (B * a ^ (-w.re)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    refine (hnorm x hx.1.le).trans (mul_le_mul_of_nonneg_left ?_ hB0)
    exact Real.rpow_le_rpow_of_nonpos ha (by linarith [hx.1]) (by linarith)
  have hIoi : IntegrableOn (fun x : ℝ => ((f x : ℝ) : ℂ) / (((x + a : ℝ)) : ℂ) ^ w)
      (Ioi (c + 1)) := by
    have hint : IntegrableOn (fun x : ℝ => B * x ^ (-w.re)) (Ioi (c + 1)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith)).const_mul B
    refine hint.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
    refine (hnorm x (by linarith [mem_Ioi.mp hx])).trans (mul_le_mul_of_nonneg_left ?_ hB0)
    exact Real.rpow_le_rpow_of_nonpos hx0 (by linarith) (by linarith)
  have hU : Ioi c = Ioc c (c + 1) ∪ Ioi (c + 1) := (Ioc_union_Ioi_eq_Ioi (by linarith)).symm
  rw [hU]
  exact hIoc.union hIoi

/-- `s ∫_k^{k+1} (x+a)^{-(s+1)} dx = (k+a)^{-s} - (k+1+a)^{-s}` for real `a > 0`, `k ≥ 0`. -/
private lemma mul_integral_unit_one_div_add_cpow {s : ℂ} (hs : s ≠ 0) {a : ℝ} (ha : 0 < a) (k : ℕ) :
    s * ∫ x in (k : ℝ)..(k + 1), 1 / (((x + a : ℝ)) : ℂ) ^ (s + 1) =
      ((a : ℂ) + k) ^ (-s) - ((a : ℂ) + (k + 1 : ℕ)) ^ (-s) := by
  have hd : ∀ x ∈ uIcc (k : ℝ) (k + 1), HasDerivAt (fun y : ℝ => -((a : ℂ) + y) ^ (-s) / s)
      (1 / (((x + a : ℝ)) : ℂ) ^ (s + 1)) x := by
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    have hx0 : (0 : ℝ) ≤ x := le_trans k.cast_nonneg hx.1
    have h := ((hasDerivAt_add_ofReal_cpow (w := (a : ℂ)) (c := -s) (t := x)
      (add_ofReal_mem_slitPlane (by simpa using ha) hx0)).neg).div_const s
    convert h using 1
    rw [one_div, ← cpow_neg, show -(s + 1) = -s - 1 by ring]
    field_simp
    push_cast; ring_nf
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · push_cast
    field_simp
    ring
  · apply ContinuousOn.intervalIntegrable
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    have hxa : 0 < x + a := by linarith [le_trans k.cast_nonneg hx.1]
    have hx0 : (0 : ℝ) ≤ x := le_trans k.cast_nonneg hx.1
    have hc := (hasDerivAt_add_ofReal_cpow (w := (a : ℂ)) (c := -s - 1) (t := x)
      (add_ofReal_mem_slitPlane (by simpa using ha) hx0)).continuousAt.continuousWithinAt
      (s := uIcc (k : ℝ) (k + 1))
    refine hc.congr (fun y hy => ?_) ?_
    · rw [one_div, ← cpow_neg, show -(s + 1) = -s - 1 by ring]; push_cast; ring_nf
    · rw [one_div, ← cpow_neg, show -(s + 1) = -s - 1 by ring]; push_cast; ring_nf

/-- **Euler–Maclaurin, first order** (DLMF 25.11.5): for `s ≠ 1`, `Re s > 0`, real `a > 0` and
`N = 0, 1, 2, …`,
`ζ(s,a) = ∑_{n=0}^{N} (n+a)^{-s} + (N+a)^{1-s}/(s-1) - s ∫_N^∞ (x - ⌊x⌋)/(x+a)^{s+1} dx`. -/
@[dlmf 25.11.E5]
theorem hurwitzZetaComplex_eulerMaclaurin_one {s : ℂ} (hs : s ≠ 1) (hs0 : 0 < s.re) {a : ℝ}
    (ha : 0 < a) (N : ℕ) :
    hurwitzZetaComplex s a = (∑ n ∈ Finset.range (N + 1), 1 / ((n : ℂ) + a) ^ s) +
      ((N : ℂ) + a) ^ (1 - s) / (s - 1) -
      s * ∫ x in Ioi (N : ℝ), ((Int.fract x : ℝ) : ℂ) / (((x + a : ℝ)) : ℂ) ^ (s + 1) := by
  have hsz : s ≠ 0 := by rintro rfl; simp at hs0
  have hM : 0 < s.re + 2 * ((0 : ℕ) : ℝ) := by simpa using hs0
  have h1 := hasSum_eulerMaclaurinIncrement (M := 0) hs hM (a : ℂ) N
  simp_rw [eulerMaclaurinIncrement_eq_integral 0 hs ha] at h1
  have hfr : IntegrableOn (fun x : ℝ => ((Int.fract x : ℝ) : ℂ) / (((x + a : ℝ)) : ℂ) ^ (s + 1))
      (Ioi (N : ℝ)) :=
    integrableOn_bdd_div_add_cpow measurable_fract (B := 1)
      (fun x => by rw [abs_of_nonneg (Int.fract_nonneg x)]; exact (Int.fract_lt_one x).le)
      (by simp; linarith) ha N.cast_nonneg
  have h2 := (hasSum_intervalIntegral_unit_Ioi hfr).mul_left (-s)
  have h3 := h1.sub h2
  set u : ℕ → ℂ := fun m => ((a : ℂ) + (N + m : ℕ)) ^ (-s)
  have hterm : ∀ m : ℕ, -(pochhammer s (2 * 0 + 1) / ((2 * 0 + 1 : ℕ)! : ℂ)) *
      (∫ x in ((N + m : ℕ) : ℝ)..((N + m : ℕ) + 1), ((periodicBernoulli (2 * 0 + 1) x : ℝ) : ℂ) /
        (((x + a : ℝ)) : ℂ) ^ (s + (2 * 0 + 1 : ℕ))) -
      -s * ∫ x in ((N + m : ℕ) : ℝ)..((N + m : ℕ) + 1),
        ((Int.fract x : ℝ) : ℂ) / (((x + a : ℝ)) : ℂ) ^ (s + 1) = (u m - u (m + 1)) / 2 := by
    intro m
    set k := N + m
    have hk : (N : ℝ) ≤ k := by simp [k]
    have hsub : Ioc (k : ℝ) (k + 1) ⊆ Ioi (N : ℝ) := fun x hx => lt_of_le_of_lt hk hx.1
    have hI1 : IntervalIntegrable (fun x : ℝ => ((Int.fract x : ℝ) : ℂ) /
        (((x + a : ℝ)) : ℂ) ^ (s + 1)) volume (k : ℝ) (k + 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr (hfr.mono_set hsub)
    have hone : IntegrableOn (fun x : ℝ => (((1 : ℝ) : ℝ) : ℂ) / (((x + a : ℝ)) : ℂ) ^ (s + 1))
        (Ioi (N : ℝ)) :=
      integrableOn_bdd_div_add_cpow measurable_const (B := 1) (fun x => by simp)
        (by simp; linarith) ha N.cast_nonneg
    have hI2 : IntervalIntegrable (fun x : ℝ => 1 / (((x + a : ℝ)) : ℂ) ^ (s + 1)) volume
        (k : ℝ) (k + 1) := by
      have := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
        (hone.mono_set hsub)
      simpa using this
    have hB : ∫ x in (k : ℝ)..(k + 1), ((periodicBernoulli (2 * 0 + 1) x : ℝ) : ℂ) /
        (((x + a : ℝ)) : ℂ) ^ (s + (2 * 0 + 1 : ℕ)) =
        (∫ x in (k : ℝ)..(k + 1), ((Int.fract x : ℝ) : ℂ) / (((x + a : ℝ)) : ℂ) ^ (s + 1)) -
          1 / 2 * ∫ x in (k : ℝ)..(k + 1), 1 / (((x + a : ℝ)) : ℂ) ^ (s + 1) := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub hI1 (hI2.const_mul _)]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [periodicBernoulli, Nat.mul_zero, Nat.zero_add]
      rw [bernoulliFun_one]
      push_cast
      ring
    have hU := mul_integral_unit_one_div_add_cpow hsz ha k
    rw [hB]
    simp only [pochhammer, ascPochhammer_one, Polynomial.eval_X, mul_zero, zero_add,
        Nat.factorial_one,
      Nat.cast_one, div_one]
    simp only [u, k] at hU ⊢
    rw [show N + (m + 1) = N + m + 1 by ring]
    linear_combination hU / 2
  have hT := h3.tendsto_sum_nat
  simp_rw [hterm] at hT
  have hU0 : Tendsto (fun K : ℕ => ∑ m ∈ Finset.range K, (u m - u (m + 1)) / 2) atTop
      (𝓝 (u 0 / 2)) := by
    have hlim : Tendsto (fun K : ℕ => u K) atTop (𝓝 0) := by
      have := tendsto_add_natCast_cpow_atTop ((a : ℂ) + N) (w := -s) (by simp; linarith)
      refine this.congr fun K => ?_
      simp only [u]; push_cast; ring_nf
    have := (hlim.const_sub (u 0)).div_const 2
    rw [sub_zero] at this
    refine this.congr fun K => ?_
    rw [← Finset.sum_div, Finset.sum_range_sub']
  have hval := tendsto_nhds_unique hT hU0
  rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add] at hval
  rw [hval]
  simp only [u, eulerMaclaurinSeq, eulerMaclaurinTail, Finset.range_zero, Finset.sum_empty,
      add_zero,
    Finset.sum_range_succ]
  simp only [one_div, ← cpow_neg]
  have hc : ∀ x : ℕ, (x : ℂ) + a = a + x := fun x => add_comm _ _
  simp only [hc]
  ring

/-- The `M = 0` Euler–Maclaurin increment via `B₂(t) - B₂`:
`emD₀(s, w) = -(s(s+1)/2) ∫_0^1 (B₂(t) - B₂)(w+t)^{-s-2} dt`. -/
private lemma eulerMaclaurinIncrement_zero_eq_integral_bernoulliFun {s w : ℂ} (hs : s ≠ 1)
    (hw : 0 < w.re) :
    eulerMaclaurinIncrement 0 s w = -(s * (s + 1) / 2) *
      ∫ t in (0 : ℝ)..1, (w + t) ^ (-s - 2) * ((bernoulliFun 2 t : ℂ) - bernoulli 2) := by
  have EM := integral_eq_sum_bernoulliFun_add_integral (cpowDerivFamily s w)
    (fun j x hx => hasDerivAt_cpowDerivFamily hw j hx.1) 2
  have hs1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  have hs2 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  -- `∫_0^1 f = ((w+1)^{1-s} - w^{1-s})/(1-s)`
  have hint :
      ∫ t in (0 : ℝ)..1, cpowDerivFamily s w 0 t = ((w + 1) ^ (1 - s) - w ^ (1 - s)) / (1 - s) := by
    have hF : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun y : ℝ => (w + y) ^ (1 - s) / (1 - s))
        (cpowDerivFamily s w 0 x) x := by
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      have := (hasDerivAt_add_ofReal_cpow (c := 1 - s) (add_ofReal_mem_slitPlane hw hx.1)).div_const
        (1 - s)
      convert this using 1
      simp only [cpowDerivFamily, pow_zero, DLMF.Hypergeometric.pochhammer_zero,
          Nat.cast_zero, sub_zero,
        one_mul]
      field_simp
      ring_nf
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF]
    · simp; ring
    · apply ContinuousOn.intervalIntegrable
      intro x hx
      exact (hasDerivAt_cpowDerivFamily hw 0 (by rw [uIcc_of_le zero_le_one] at hx; exact hx.1)
        ).continuousAt.continuousWithinAt
  -- `∫_0^1 f₂ = f₁(1) - f₁(0)`
  have hint2 : ∫ t in (0 : ℝ)..1, cpowDerivFamily s w 2 t = cpowDerivFamily s w 1 1 -
      cpowDerivFamily s w 1 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt]
    · intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      exact hasDerivAt_cpowDerivFamily hw 1 hx.1
    · apply ContinuousOn.intervalIntegrable
      intro x hx
      exact (hasDerivAt_cpowDerivFamily hw 2 (by rw [uIcc_of_le zero_le_one] at hx; exact hx.1)
        ).continuousAt.continuousWithinAt
  have hI2 : IntervalIntegrable (cpowDerivFamily s w 2) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    exact (hasDerivAt_cpowDerivFamily hw 2 (by rw [uIcc_of_le zero_le_one] at hx; exact hx.1)
      ).continuousAt.continuousWithinAt
  have hsplit : s * (s + 1) * ∫ t in (0 : ℝ)..1,
      (w + t) ^ (-s - 2) * ((bernoulliFun 2 t : ℂ) - bernoulli 2) =
      (∫ t in (0 : ℝ)..1, cpowDerivFamily s w 2 t * (bernoulliFun 2 t : ℂ)) -
        bernoulli 2 * ∫ t in (0 : ℝ)..1, cpowDerivFamily s w 2 t := by
    have hB2 : IntervalIntegrable (fun t : ℝ => cpowDerivFamily s w 2 t * (bernoulliFun 2 t : ℂ))
        volume 0 1 :=
      hI2.mul_continuousOn (Complex.continuous_ofReal.comp
        (continuous_bernoulliFun 2)).continuousOn
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hB2 (hI2.const_mul _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [cpowDerivFamily, DLMF.Hypergeometric.pochhammer_succ,
        DLMF.Hypergeometric.pochhammer_zero]
    push_cast
    ring_nf
  have hb1 : bernoulliFun 2 1 = bernoulli 2 := by
    rw [bernoulliFun_endpoints_eq_of_ne_one (by norm_num), bernoulliFun_eval_zero]
  have hb0 : bernoulliFun 2 0 = bernoulli 2 := bernoulliFun_eval_zero _
  rw [hint, Finset.sum_range_succ, Finset.sum_range_one] at EM
  simp only [bernoulliFun_one, hb1, hb0, zero_add, pow_zero, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, div_one, one_mul, even_two, Even.neg_pow,
    one_pow] at EM
  have h0 : cpowDerivFamily s w 0 1 = (w + 1) ^ (-s) := by
                                                          simp [cpowDerivFamily,
                                                            DLMF.Hypergeometric.pochhammer_zero]
  have h0' : cpowDerivFamily s w 0 0 = w ^ (-s) := by
      simp [cpowDerivFamily, DLMF.Hypergeometric.pochhammer_zero]
  rw [h0, h0'] at EM
  rw [hint2] at hsplit
  unfold eulerMaclaurinIncrement eulerMaclaurinTail
  simp only [Finset.range_zero, Finset.sum_empty, add_zero]
  rw [show ((w + 1) ^ (1 - s) - w ^ (1 - s)) / (1 - s) =
    -(((w + 1) ^ (1 - s) - w ^ (1 - s)) / (s - 1)) by rw [← div_neg, neg_sub]] at EM
  set I := ∫ t in (0 : ℝ)..1, (w + t) ^ (-s - 2) * ((bernoulliFun 2 t : ℂ) - bernoulli 2)
  set J := ∫ t in (0 : ℝ)..1, cpowDerivFamily s w 2 t * (bernoulliFun 2 t : ℂ)
  have h2f : ((2 ! : ℕ) : ℂ) = 2 := by norm_num [Nat.factorial]
  rw [h2f] at EM
  push_cast at EM hsplit
  linear_combination (-1 : ℂ) * EM + (1 / 2 : ℂ) * hsplit

/-- The `M = 0` increment at a real point as an integral against `B̃₂ - B₂`. -/
private lemma eulerMaclaurinIncrement_zero_eq_integral_periodicBernoulli {s : ℂ} (hs : s ≠ 1)
    {a : ℝ} (ha : 0 < a) (k : ℕ) :
    eulerMaclaurinIncrement 0 s ((a : ℂ) + k) = -(s * (s + 1) / 2) *
      ∫ x in (k : ℝ)..(k + 1),
        ((periodicBernoulli 2 x - bernoulli 2 : ℝ) : ℂ) / (((x + a : ℝ)) : ℂ) ^ (s + 2) := by
  rw [eulerMaclaurinIncrement_zero_eq_integral_bernoulliFun hs (by simp; positivity)]
  congr 1
  have hsub := intervalIntegral.integral_comp_add_right (a := 0) (b := 1)
    (fun x : ℝ => ((periodicBernoulli 2 x - bernoulli 2 : ℝ) : ℂ) /
      (((x + a : ℝ)) : ℂ) ^ (s + 2)) (k : ℝ)
  simp only [zero_add] at hsub
  rw [show (k : ℝ) + 1 = 1 + k by ring, ← hsub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (1 : ℝ)] with t ht htI
  rw [uIoc_of_le zero_le_one] at htI
  have hfr : Int.fract (t + k) = t := by
    rw [Int.fract_add_natCast, Int.fract_eq_self.mpr ⟨htI.1.le, lt_of_le_of_ne htI.2 ht⟩]
  rw [periodicBernoulli, hfr, div_eq_mul_inv, ← cpow_neg, mul_comm]
  congr 2 <;> push_cast <;> ring

/-- **Euler–Maclaurin with `B̃₂`** (DLMF 25.11.6): for `s ≠ 1`, `Re s > -1`, real `a > 0`,
`ζ(s,a) = a^{-s}(1/2 + a/(s-1)) - (s(s+1)/2) ∫_0^∞ (B̃₂(x) - B₂)/(x+a)^{s+2} dx`,
with the periodic Bernoulli function `B̃₂ = periodicBernoulli 2` (§24.2(iii)). -/
@[dlmf 25.11.E6]
theorem hurwitzZetaComplex_eulerMaclaurin_two {s : ℂ} (hs : s ≠ 1) (hs0 : -1 < s.re) {a : ℝ}
    (ha : 0 < a) :
    hurwitzZetaComplex s a = (a : ℂ) ^ (-s) * (1 / 2 + a / (s - 1)) -
      s * (s + 1) / 2 * ∫ x in Ioi (0 : ℝ),
        ((periodicBernoulli 2 x - bernoulli 2 : ℝ) : ℂ) / (((x + a : ℝ)) : ℂ) ^ (s + 2) := by
  -- the `M = 0` sequence converges for `Re s > -1`
  have hT0 : Tendsto (eulerMaclaurinSeq 0 s a) atTop (𝓝 (hurwitzZetaComplex s a)) := by
    have h1 := tendsto_eulerMaclaurinSeq_hurwitzZetaComplex (M := 1) (z := (a : ℂ)) hs
        (by simp; linarith)
    have h2 := (tendsto_add_natCast_cpow_atTop (a : ℂ) (w := -s - (2 * ((0 : ℕ) : ℂ) + 1))
      (by simp; linarith)).const_mul (eulerMaclaurinCoeff s 0)
    rw [mul_zero] at h2
    have := h1.sub h2
    rw [sub_zero] at this
    refine this.congr fun N => ?_
    rw [eulerMaclaurinSeq_succ_left]; ring
  have hP : Tendsto (fun K : ℕ => ∑ m ∈ Finset.range K, eulerMaclaurinIncrement 0 s
      ((a : ℂ) + (0 + m : ℕ)))
      atTop (𝓝 (hurwitzZetaComplex s a - eulerMaclaurinSeq 0 s a 0)) := by
    refine (hT0.sub_const _).congr fun K => ?_
    rw [← zero_add K, eulerMaclaurinSeq_add, zero_add]; ring
  have hterm : ∀ m : ℕ, eulerMaclaurinIncrement 0 s ((a : ℂ) + (0 + m : ℕ)) = -(s * (s + 1) / 2) *
      ∫ x in ((0 + m : ℕ) : ℝ)..((0 + m : ℕ) + 1),
        ((periodicBernoulli 2 x - bernoulli 2 : ℝ) : ℂ) / (((x + a : ℝ)) : ℂ) ^ (s + 2) :=
    fun m => eulerMaclaurinIncrement_zero_eq_integral_periodicBernoulli hs ha (0 + m)
  simp_rw [hterm] at hP
  have hint : IntegrableOn (fun x : ℝ => ((periodicBernoulli 2 x - bernoulli 2 : ℝ) : ℂ) /
      (((x + a : ℝ)) : ℂ) ^ (s + 2)) (Ioi ((0 : ℕ) : ℝ)) := by
    obtain ⟨B, hB⟩ : ∃ B, ∀ y ∈ Icc (0 : ℝ) 1, ‖bernoulliFun 2 y‖ ≤ B :=
      IsCompact.exists_bound_of_continuousOn isCompact_Icc (continuous_bernoulliFun 2).continuousOn
    refine integrableOn_bdd_div_add_cpow ((measurable_periodicBernoulli 2).sub_const _)
      (B := B + |(bernoulli 2 : ℝ)|) (fun x => ?_) (by simp; linarith) ha (by simp)
    have := hB _ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    have h2 := abs_sub (periodicBernoulli 2 x) (bernoulli 2 : ℝ)
    rw [Real.norm_eq_abs] at this
    simp only [periodicBernoulli] at h2 ⊢
    linarith
  have h2 := ((hasSum_intervalIntegral_unit_Ioi hint).mul_left (-(s * (s + 1) / 2))).tendsto_sum_nat
  have hval := tendsto_nhds_unique hP h2
  rw [sub_eq_iff_eq_add] at hval
  rw [hval, Nat.cast_zero]
  simp only [eulerMaclaurinSeq, eulerMaclaurinTail, Finset.range_zero, Finset.sum_empty,
      Nat.cast_zero, add_zero,
    zero_add]
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hp : (a : ℂ) ^ (1 - s) = a * a ^ (-s) := by
    rw [sub_eq_add_neg, cpow_add _ _ ha0, cpow_one]
  rw [hp]
  ring

/-- **Euler–Maclaurin of order `2n+1`** (DLMF 25.11.7): for `s ≠ 1`, real `a > 0`, `n ≥ 1` and
`Re s > -2n`,
`ζ(s,a) = a^{-s} + (1+a)^{-s}(1/2 + (1+a)/(s-1)) + ∑_{k=1}^{n} C(s+2k-2, 2k-1) (B_{2k}/2k)
(1+a)^{-(s+2k-1)} - C(s+2n, 2n+1) ∫_1^∞ B̃_{2n+1}(x)/(x+a)^{s+2n+1}
dx`. This is stronger than DLMF, which assumes `n ≥ 1`. -/
@[dlmf 25.11.E7]
theorem hurwitzZetaComplex_eulerMaclaurin' {s : ℂ} (hs : s ≠ 1) {a : ℝ} (ha : 0 < a) {n : ℕ}
    (hsn : -(2 * n : ℝ) < s.re) :
    hurwitzZetaComplex s a = (a : ℂ) ^ (-s) + (1 + (a : ℂ)) ^ (-s) * (1 / 2 + (1 + a) / (s - 1)) +
      (∑ k ∈ Finset.Icc 1 n, Ring.choose (s + 2 * k - 2) (2 * k - 1) *
        ((bernoulli (2 * k) : ℂ) / (2 * k)) * (1 + (a : ℂ)) ^ (-(s + 2 * k - 1))) -
      Ring.choose (s + 2 * n) (2 * n + 1) * ∫ x in Ioi (1 : ℝ),
        ((periodicBernoulli (2 * n + 1) x : ℝ) : ℂ) / (((x + a : ℝ)) : ℂ) ^ (s + 2 * n + 1) := by
  have hM : 0 < s.re + 2 * (n : ℝ) := by linarith
  have h1 := hasSum_eulerMaclaurinIncrement (M := n) hs hM (a : ℂ) 1
  simp_rw [eulerMaclaurinIncrement_eq_integral n hs ha] at h1
  have hint := integrableOn_periodicBernoulli_div_add_cpow (2 * n + 1)
    (w := s + (2 * n + 1 : ℕ)) (by push_cast; simp; linarith) ha.le (c := ((1 : ℕ) : ℝ)) (by simp)
  have h2 := (hasSum_intervalIntegral_unit_Ioi hint).mul_left
    (-(pochhammer s (2 * n + 1) / (2 * n + 1 : ℕ)!))
  have heq := h1.unique h2
  rw [sub_eq_iff_eq_add] at heq
  rw [heq]
  have hI : ∫ x in Ioi ((1 : ℕ) : ℝ), ((periodicBernoulli (2 * n + 1) x : ℝ) : ℂ) /
      (((x + a : ℝ)) : ℂ) ^ (s + (2 * n + 1 : ℕ)) = ∫ x in Ioi (1 : ℝ),
        ((periodicBernoulli (2 * n + 1) x : ℝ) : ℂ) / (((x + a : ℝ)) : ℂ) ^ (s + 2 * n + 1) := by
    rw [Nat.cast_one]
    congr 1; funext x; congr 2; push_cast; ring
  have hc : Ring.choose (s + 2 * n) (2 * n + 1) = pochhammer s (2 * n + 1) / (2 * n + 1 : ℕ)! := by
    rw [← ringChoose_add_sub_one_eq_pochhammer_div_factorial]; congr 1; push_cast; ring
  have h1a : (1 + (a : ℂ)) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hp : (1 + (a : ℂ)) ^ (1 - s) = (1 + a) * (1 + a) ^ (-s) := by
    rw [sub_eq_add_neg, cpow_add _ _ h1a, cpow_one]
  have hsum : ∑ k ∈ Finset.Icc 1 n, Ring.choose (s + 2 * k - 2) (2 * k - 1) *
        ((bernoulli (2 * k) : ℂ) / (2 * k)) * (1 + (a : ℂ)) ^ (-(s + 2 * k - 1)) =
      ∑ k ∈ Finset.range n, eulerMaclaurinCoeff s k * ((a : ℂ) + 1) ^ (-s - (2 * k + 1)) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, add_tsub_cancel_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hck : Ring.choose (s + 2 * ((1 + k : ℕ) : ℂ) - 2) (2 * (1 + k) - 1) =
        pochhammer s (2 * k + 1) / (2 * k + 1 : ℕ)! := by
      rw [show 2 * (1 + k) - 1 = 2 * k + 1 by omega,
        ← ringChoose_add_sub_one_eq_pochhammer_div_factorial]
      congr 1; push_cast; ring
    rw [hck, eulerMaclaurinCoeff, show 2 * k + 2 = 2 * (1 + k) by ring]
    have hf : ((2 * (1 + k))! : ℂ) = (2 * (1 + k) : ℕ) * ((2 * k + 1 : ℕ)! : ℂ) := by
      rw [show 2 * (1 + k) = (2 * k + 1) + 1 by ring, Nat.factorial_succ]; push_cast; ring
    have hf0 : ((2 * k + 1 : ℕ)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hk0 : (2 * ((1 + k : ℕ) : ℂ)) ≠ 0 := by
      apply mul_ne_zero two_ne_zero; exact_mod_cast Nat.succ_ne_zero k ∘ (by omega)
    rw [hf, show (-(s + 2 * ((1 + k : ℕ) : ℂ) - 1)) = -s - (2 * k + 1) by push_cast; ring,
      add_comm (1 : ℂ) a]
    push_cast at hk0 ⊢
    field_simp
  rw [hI, hc, hsum]
  simp only [eulerMaclaurinSeq, eulerMaclaurinTail, Finset.sum_range_one, Nat.cast_zero, add_zero,
      Nat.cast_one]
  rw [add_comm (a : ℂ) 1, hp]
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  field_simp
  ring

/-- **Euler–Maclaurin of order `2n+1`** (DLMF 25.11.7): for `s ≠ 1`, real `a > 0`, `n ≥ 1` and
`Re s > -2n`,
`ζ(s,a) = a^{-s} + (1+a)^{-s}(1/2 + (1+a)/(s-1)) + ∑_{k=1}^{n} C(s+2k-2, 2k-1) (B_{2k}/2k)
(1+a)^{-(s+2k-1)} - C(s+2n, 2n+1) ∫_1^∞ B̃_{2n+1}(x)/(x+a)^{s+2n+1} dx`. -/
@[dlmf 25.11.E7]
theorem hurwitzZetaComplex_eulerMaclaurin {s : ℂ} (hs : s ≠ 1) {a : ℝ} (ha : 0 < a) {n : ℕ}
    (_hn : 1 ≤ n) (hsn : -(2 * n : ℝ) < s.re) :
    hurwitzZetaComplex s a = (a : ℂ) ^ (-s) + (1 + (a : ℂ)) ^ (-s) * (1 / 2 + (1 + a) / (s - 1)) +
      (∑ k ∈ Finset.Icc 1 n, Ring.choose (s + 2 * k - 2) (2 * k - 1) *
        ((bernoulli (2 * k) : ℂ) / (2 * k)) * (1 + (a : ℂ)) ^ (-(s + 2 * k - 1))) -
      Ring.choose (s + 2 * n) (2 * n + 1) * ∫ x in Ioi (1 : ℝ),
        ((periodicBernoulli (2 * n + 1) x : ℝ) : ℂ) / (((x + a : ℝ)) : ℂ) ^ (s + 2 * n + 1) :=
  hurwitzZetaComplex_eulerMaclaurin' hs ha hsn

/-! ### §25.11(iv) Series representations -/

/-- **Duplication by the alternating series** (DLMF 25.11.8): for `Re s > 0`, `s ≠ 1` and
`0 < a ≤ 1`, `ζ(s, a/2) = ζ(s, a/2 + 1/2) + 2^s ∑_{n≥0} (-1)^n/(n+a)^s`. The alternating series
converges (conditionally for `Re s ≤ 1`); it is stated as the limit of its partial sums. -/
@[dlmf 25.11.E8]
theorem hurwitzZeta_half_eq_add_alternating {s : ℂ} (hs : s ≠ 1) (hs0 : 0 < s.re) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n / ((n : ℂ) + a) ^ s) atTop
      (𝓝 ((hurwitzZeta ((a / 2 : ℝ) : UnitAddCircle) s -
        hurwitzZeta ((a / 2 + 1 / 2 : ℝ) : UnitAddCircle) s) / 2 ^ s)) := by
  have hb : ∀ N, ‖∑ n ∈ Finset.range N, (-1 : ℂ) ^ n‖ ≤ 1 := by
    intro N
    rw [geom_sum_eq (by norm_num : (-1 : ℂ) ≠ 1), norm_div]
    have : ‖(-1 : ℂ) ^ N - 1‖ ≤ 2 := by
      calc ‖(-1 : ℂ) ^ N - 1‖ ≤ ‖(-1 : ℂ) ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, norm_neg, norm_one, one_pow]; norm_num
    rw [show ‖(-1 : ℂ) - 1‖ = 2 by norm_num]
    linarith
  obtain ⟨G, hG, hT⟩ := exists_differentiableOn_tendsto_sum_mul_cpow hb ha0
  have hterm : ∀ (n : ℕ) (t : ℂ), (-1 : ℂ) ^ n / ((n : ℂ) + a) ^ t =
      (-1 : ℂ) ^ n * (((n + a : ℝ)) : ℂ) ^ (-t) := by
    intro n t; rw [cpow_neg, div_eq_mul_inv]; push_cast; ring
  set H : ℂ → ℂ := fun t => (hurwitzZeta ((a / 2 : ℝ) : UnitAddCircle) t -
    hurwitzZeta ((a / 2 + 1 / 2 : ℝ) : UnitAddCircle) t) / 2 ^ t
  have hH : DifferentiableOn ℂ H ({t : ℂ | 0 < t.re} \ {1}) := by
    intro t ht
    have ht1 : t ≠ 1 := ht.2
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.div ((differentiableAt_hurwitzZeta _ ht1).sub
      (differentiableAt_hurwitzZeta _ ht1)) ?_ ?_
    · exact (differentiableAt_id.const_cpow (Or.inl two_ne_zero))
    · rw [Ne, cpow_eq_zero_iff]; simp
  have hU : IsOpen ({t : ℂ | 0 < t.re} \ {1}) :=
    (isOpen_lt continuous_const continuous_re).sdiff isClosed_singleton
  have heq : EqOn G H ({t : ℂ | 0 < t.re} \ {1}) := by
    refine ((hG.mono sdiff_subset).analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
      (hH.analyticOnNhd hU) isPreconnected_re_pos_diff_one
      (show (2 : ℂ) ∈ ({t : ℂ | 0 < t.re} \ {1}) by norm_num) ?_
    have hopen : IsOpen {t : ℂ | 1 < t.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with t ht
    refine tendsto_nhds_unique (hT t (by linarith)) ?_
    have h2 : (2 : ℂ) ^ t ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; simp
    have hsplit : ∀ k : ℕ, ∀ b : ℝ, 0 ≤ b → ((((2 * k : ℕ) : ℂ) + 2 * b)) ^ t =
        2 ^ t * ((k : ℂ) + b) ^ t := by
      intro k b hb
      rw [show (((2 * k : ℕ) : ℂ) + 2 * b) = ((2 : ℝ) : ℂ) * (((k + b : ℝ)) : ℂ) by push_cast; ring,
        mul_cpow_ofReal_nonneg (by norm_num) (by positivity)]
      push_cast; ring_nf
    have he := (hasSum_hurwitzZeta_of_one_lt_re (a := a / 2) ⟨by positivity, by linarith⟩
      ht).div_const (2 ^ t)
    have ho := ((hasSum_hurwitzZeta_of_one_lt_re (a := a / 2 + 1 / 2) ⟨by positivity, by linarith⟩
      ht).div_const (2 ^ t)).neg
    have hs := HasSum.even_add_odd (f := fun n : ℕ => (-1 : ℂ) ^ n / ((n : ℂ) + a) ^ t)
      (he.congr_fun fun k => ?_) (ho.congr_fun fun k => ?_)
    · rw [← neg_div, ← add_div, ← sub_eq_add_neg] at hs
      refine hs.tendsto_sum_nat.congr fun N => Finset.sum_congr rfl fun n _ => hterm n t
    · have := hsplit k (a / 2) (by positivity)
      rw [show (-1 : ℂ) ^ (2 * k) = 1 by rw [pow_mul]; norm_num,
        show ((2 * k : ℕ) : ℂ) + a = ((2 * k : ℕ) : ℂ) + 2 * ((a / 2 : ℝ) : ℂ) by push_cast; ring,
        this]
      push_cast
      field_simp
    · have := hsplit k (a / 2 + 1 / 2) (by positivity)
      rw [show (-1 : ℂ) ^ (2 * k + 1) = -1 by rw [pow_succ, pow_mul]; norm_num,
        show ((2 * k + 1 : ℕ) : ℂ) + a = ((2 * k : ℕ) : ℂ) + 2 * ((a / 2 + 1 / 2 : ℝ) : ℂ) by
        push_cast; ring, this]
      push_cast
      field_simp
  have hGs := heq ⟨hs0, hs⟩
  simp only [H] at hGs
  rw [← hGs]
  exact (hT s hs0).congr fun N => Finset.sum_congr rfl fun n _ => (hterm n s).symm

/-- **Hurwitz's Fourier series** (DLMF 25.11.9): `ζ(1-s, a) = (2Γ(s)/(2π)^s) ∑_{n≥1} n^{-s}
cos(πs/2 - 2nπa)` for `Re s > 0` if `0 < a < 1`, and `Re s > 1` if `a = 1`; partial-sum limit
(the series converges conditionally for `0 < Re s ≤ 1`). -/
@[dlmf 25.11.E9]
theorem hurwitzZeta_one_sub_fourier {s : ℂ} {a : ℝ}
    (h : (0 < a ∧ a < 1 ∧ 0 < s.re) ∨ (a = 1 ∧ 1 < s.re)) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
        1 / ((n : ℂ) + 1) ^ s * Complex.cos (π * s / 2 - 2 * (n + 1) * π * a)) atTop
      (𝓝 (hurwitzZeta (a : UnitAddCircle) (1 - s) * (2 * π) ^ s / (2 * Gamma s))) := by
  have hs0 : 0 < s.re := by rcases h with ⟨-, -, h⟩ | ⟨-, h⟩ <;> linarith
  have hnot : ∀ m : ℕ, s ≠ -m := fun m hm => by
    have := congrArg Complex.re hm; simp at this; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have hcond : ∀ x : ℝ, (0 < a ∧ a < 1 → ∀ m : ℤ, x ≠ m) →
      (((∀ m : ℤ, x ≠ m) ∧ 0 < s.re) ∨ 1 < s.re) := by
    intro x hx
    rcases h with ⟨h1, h2, h3⟩ | ⟨-, h4⟩
    · exact Or.inl ⟨hx ⟨h1, h2⟩, h3⟩
    · exact Or.inr h4
  have hnz : ∀ m : ℤ, 0 < a → a < 1 → a ≠ m := fun m h1 h2 hm => by
    subst hm
    have : (0 : ℤ) < m := by exact_mod_cast h1
    have : m < 1 := by exact_mod_cast h2
    omega
  have hA := tendsto_sum_exp_div_cpow_expZeta (x := a) (hcond a fun h' m => hnz m h'.1 h'.2)
  have hB := tendsto_sum_exp_div_cpow_expZeta (x := -a) (hcond (-a) fun h' m hm =>
    hnz (-m) h'.1 h'.2 (by push_cast; linarith))
  have hs' : (a : UnitAddCircle) ≠ 0 ∨ s ≠ 1 := by
    rcases h with ⟨h1, h2, -⟩ | ⟨-, h4⟩
    · left
      rw [Ne, AddCircle.coe_eq_zero_iff]
      rintro ⟨m, hm⟩
      exact hnz m h1 h2 (by simpa using hm.symm)
    · right; rintro rfl; simp at h4
  have hG : Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
  have h2π : (2 * π : ℂ) ^ s ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; simp [Real.pi_ne_zero]
  rw [hurwitzZeta_one_sub _ hnot hs', ← AddCircle.coe_neg] at *
  have hlim := ((hB.const_mul (cexp (π * I * s / 2))).add
    (hA.const_mul (cexp (-π * I * s / 2)))).div_const 2
  convert hlim using 1
  · funext N
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hn : ((n : ℂ) + 1) ^ s ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]; push Not; intro h0; exact absurd h0 (by norm_cast)
    rw [Complex.cos]
    have e1 : cexp ((π * s / 2 - 2 * (n + 1) * π * a) * I) =
        cexp (π * I * s / 2) * cexp (2 * π * I * (n + 1) * ((-a : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; push_cast; ring_nf
    have e2 : cexp (-(π * s / 2 - 2 * (n + 1) * π * a) * I) =
        cexp (-π * I * s / 2) * cexp (2 * π * I * (n + 1) * (a : ℂ)) := by
      rw [← Complex.exp_add]; ring_nf
    rw [e1, e2]
    field_simp
  · congr 1
    rw [cpow_neg]
    field_simp
    ring_nf

/-- Natural shifts preserve exclusion of the Hurwitz pole when nonpositive integers are excluded. -/
private lemma hurwitz_shift_ne_one {s : ℂ} (hs : s ≠ 1) (hs' : ∀ m : ℕ, s ≠ -m) (n : ℕ) :
    s + n ≠ 1 := by
  cases n with
  | zero => simpa using hs
  | succ n =>
    intro he
    apply hs' n
    push_cast at he
    linear_combination he

/-- Repeated differentiation in the second Hurwitz parameter gives a rising factorial
and a natural shift of the first parameter, on the right half-plane. -/
theorem iteratedDeriv_hurwitzZetaComplex_param {s a : ℂ} (hs : s ≠ 1) (hs' : ∀ m : ℕ, s ≠ -m)
    (ha : 0 < a.re) (n : ℕ) :
    iteratedDeriv n (hurwitzZetaComplex s) a =
      (-1) ^ n * pochhammer s n * hurwitzZetaComplex (s + n) a := by
  induction n generalizing a with
  | zero => simp [DLMF.Hypergeometric.pochhammer_zero]
  | succ n ih =>
    have heq : iteratedDeriv n (hurwitzZetaComplex s) =ᶠ[𝓝 a]
        (fun w => (-1) ^ n * pochhammer s n * hurwitzZetaComplex (s + n) w) := by
      filter_upwards [isOpen_lt continuous_const continuous_re |>.mem_nhds ha] with w hw
      exact ih hw
    rw [iteratedDeriv_succ, heq.deriv_eq]
    have hs0 : s + n ≠ 0 := by intro he; apply hs' n; linear_combination he
    have hD := (hasDerivAt_hurwitzZetaComplex_param' hs0
      (hurwitz_shift_ne_one hs hs' n) ha).const_mul ((-1) ^ n * pochhammer s n)
    rw [hD.deriv, DLMF.Hypergeometric.pochhammer_succ, pow_succ]
    push_cast
    rw [show s + (n + 1) = s + n + 1 by ring]
    ring

/-- DLMF 25.11.10: for `s ≠ 1`, `|a - 1| < 1` and nonpole `s`,
`ζ(s,a) = ∑_{n≥0} ((s)_n/n!) ζ(n+s) (1-a)^n`.
At `s = 0, -1, -2, …`, the term with `n + s = 1` requires the limit of
`(s)_n ζ(n+s)`. The totalized product gives zero, so the nonpole hypothesis is essential
for this series formulation (`not_hasSum_hurwitzZetaComplex_taylor_zero`). -/
@[dlmf 25.11.E10]
theorem hasSum_hurwitzZetaComplex_taylor {s a : ℂ} (hs : s ≠ 1) (hs' : ∀ m : ℕ, s ≠ -m)
    (ha : ‖a - 1‖ < 1) :
    HasSum (fun n : ℕ => pochhammer s n / n ! * riemannZeta (n + s) * (1 - a) ^ n)
      (hurwitzZetaComplex s a) := by
  have hpos : ∀ z ∈ Metric.ball (1 : ℂ) 1, 0 < z.re := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h := abs_re_le_norm (z - 1)
    simp only [sub_re, one_re] at h
    linarith [neg_abs_le (z.re - 1)]
  have hd := (differentiableOn_hurwitzZetaComplex_param' hs).mono hpos
  have hT := Complex.hasSum_taylorSeries_on_ball hd
    (show a ∈ Metric.ball (1 : ℂ) 1 by simpa [Metric.mem_ball, dist_eq_norm] using ha)
  refine hT.congr_fun fun n => ?_
  rw [iteratedDeriv_hurwitzZetaComplex_param hs hs' (by simp) n, hurwitzZetaComplex_one
      (hurwitz_shift_ne_one hs hs' n)]
  simp only [smul_eq_mul]
  rw [show (1 - a) ^ n = (-1 : ℂ) ^ n * (a - 1) ^ n by rw [← mul_pow]; congr 1; ring,
    add_comm s (n : ℂ)]
  ring

end DLMF.Zeta
end
end
