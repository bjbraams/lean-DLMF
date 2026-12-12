/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import DLMF.Legendre.Basic.Associated
public import DLMFMathlib.Analysis.ODE.Wronskian
import DLMF.Legendre.Connections
import DLMF.Legendre.IntegerTheory
import DLMF.Legendre.ZeroCounts
import DLMF.Legendre.ZeroTools
import DLMF.Legendre.Laplace
import DLMF.OrthogonalPolynomials.Legendre
import DLMF.Legendre.Associated.Wronskians
import DLMF.Legendre.Associated.ConjugationAndValues
import DLMFMathlib.Analysis.ODE.SturmCount
import DLMF.Legendre.Basic.Properties
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.ParameterAnalyticity

/-!
# Real Ferrers solutions and their Wronskian

Integer and fractional parts of the degree, the zero sets of real Ferrers solutions, their
Wronskian, and the zero counts of `𝖯^μ_ν` in `(-1, 1)` for real parameters (DLMF §14.16(ii)).

## Main definitions

* `legendreIntegerPart`, `legendreFractionalPart`: `⌊μ⌋` and `δ_μ = μ - ⌊μ⌋` (DLMF 14.16.1).
* `ferrersZeroSet`: the set of zeros of `𝖯^μ_ν` or `𝖰^μ_ν` in `(-1, 1)`.
* `ferrersPExtraZero`: the cases of DLMF §14.16(ii) in which `𝖯^μ_ν` has an extra zero.

## Main results

* `ferrersP_zero_count`: for nonintegral `ν ≥ -1/2` and `μ`, `𝖯^μ_ν` has
  `max(⌈ν - |μ|⌉, 0)` zeros in `(-1, 1)`, plus one in the extra-zero cases (DLMF §14.16(ii)).
* `ferrersP_nonpositive_order_zero_count`, `FerrersZeros.posInt_zero_count`,
  `ferrersP_nat_degree_zero_count`: the cases `μ ≤ 0`, integral order, and integral degree.

## Implementation notes

DLMF erratum, confirmed by a counterexample: DLMF §14.16(ii) prints the first extra-zero case as
`n > m, δ_ν ≤ δ_μ`; together with the count case `n ≥ m, δ_ν > δ_μ` this omits
`n = m, δ_ν ≤ δ_μ`, where `𝖯^μ_ν` has the extra zero (for example at `(ν, μ) = (1/4, 3/4)`).
`ferrersPExtraZero` uses `n ≥ m`.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

namespace DLMF.Legendre

attribute [local instance] Classical.propDecidable

/-- DLMF 14.16.1: the integer part `⌊μ⌋` of the order `μ`, so that `μ = ⌊μ⌋ + δ_μ` with `0 ≤ δ_μ <
1`. -/
@[expose,
  dlmf 14.16.E1]
def legendreIntegerPart (μ : ℝ) : ℤ :=
  ⌊μ⌋

/-- The defining equation of `legendreIntegerPart`. -/
theorem legendreIntegerPart_def (μ : ℝ) :
    legendreIntegerPart μ = ⌊μ⌋ := rfl

/-- DLMF 14.16.1: the fractional part `δ_μ = μ - ⌊μ⌋`. -/
@[expose,
  dlmf 14.16.E1]
def legendreFractionalPart (μ : ℝ) : ℝ :=
  μ-⌊μ⌋

/-- The defining equation of `legendreFractionalPart`. -/
theorem legendreFractionalPart_def (μ : ℝ) :
    legendreFractionalPart μ = μ-⌊μ⌋ := rfl

/-- The set of zeros in `(-1, 1)` of `𝖰^μ_ν` (if `second`) or of `𝖯^μ_ν` (otherwise), for real `ν,
μ`. -/
@[expose]
def ferrersZeroSet (second : Bool) (ν μ : ℝ) : Set ℝ :=
  {x : ℝ | x ∈ Ioo (-1:ℝ) 1 ∧ (if second then ferrersQ ν μ x else ferrersP ν μ x)=0}

/-- The defining equation of `ferrersZeroSet`. -/
theorem ferrersZeroSet_def (second : Bool) (ν μ : ℝ) :
    ferrersZeroSet second ν μ =
      {x : ℝ | x ∈ Ioo (-1:ℝ) 1 ∧ (if second then ferrersQ ν μ x else ferrersP ν μ x)=0} := rfl

/-- Extra-zero cases in DLMF 14.16(ii), away from integer parameters. DLMF prints the first case
as `n > m, δν ≤ δμ`; together with its count case `n ≥ m, δν > δμ` this omits `n = m, δν ≤ δμ`,
where 𝖯^μ_ν has the extra zero (e.g. (ν, μ) = (1/4, 3/4), (1.2, 1.7), (0.3, 0.3): one zero each).
Corrected to `n ≥ m` (DLMF erratum). -/
@[expose]
def ferrersPExtraZero (ν μ : ℝ) : Bool :=
  decide (0 < μ ∧ ((⌊μ⌋ ≤ ⌊ν⌋ ∧ legendreFractionalPart ν ≤ legendreFractionalPart μ) ∨
      (⌊ν⌋ < ⌊μ⌋ ∧ Even (⌊μ⌋-⌊ν⌋))))

/-- The defining equation of `ferrersPExtraZero`. -/
theorem ferrersPExtraZero_def (ν μ : ℝ) :
    ferrersPExtraZero ν μ =
      decide (0 < μ ∧ ((⌊μ⌋ ≤ ⌊ν⌋ ∧ legendreFractionalPart ν ≤ legendreFractionalPart μ) ∨
          (⌊ν⌋ < ⌊μ⌋ ∧ Even (⌊μ⌋-⌊ν⌋)))) := rfl

/-- The zero set of `𝖯^μ_ν` in `(-1, 1)` through the real part. -/
theorem FerrersZeros.ferrersZeroSet_false (ν μ : ℝ) : ferrersZeroSet false ν μ =
    {x | x ∈ Ioo (-1:ℝ) 1 ∧ (ferrersP ν μ x).re = 0} := by
  ext x
  simp only [ferrersZeroSet, Bool.false_eq_true, ite_false, mem_ofPred_eq]
  refine and_congr_right fun hx => ⟨fun h => by rw [h, zero_re], fun h => ?_⟩
  rw [(LegendreSturm.ferrersP_real_data ν μ hx).1, h, ofReal_zero]

/-- The nonpositive-order case, including integral parameters. -/
theorem ferrersP_nonpositive_order_zero_count {ν μ : ℝ} (hν : -1/2 ≤ ν) (hμ : μ ≤ 0) :
    Set.Finite (ferrersZeroSet false ν μ) ∧
        (ferrersZeroSet false ν μ).ncard=(max (⌈ν-|μ|⌉:ℤ) 0).toNat := by
  have h := LegendreSturm.ferrersP_neg_order_zero_count (ν := ν) (m := -μ) (by linarith) hν
  simp only [neg_neg] at h
  rw [FerrersZeros.ferrersZeroSet_false, abs_of_nonpos hμ, sub_neg_eq_add]
  rw [sub_neg_eq_add] at h
  exact h

/-- The integral-order zero count, reduced to the order `-m` by DLMF 14.9.3. -/
theorem FerrersZeros.posInt_zero_count {ν : ℝ} (hν : -1/2 ≤ ν) (m : ℕ)
    (hnondeg : ∃ x ∈ Ioo (-1:ℝ) 1, ferrersP ν m x ≠ 0) :
    Set.Finite (ferrersZeroSet false ν m) ∧
        (ferrersZeroSet false ν m).ncard=(max (⌈ν-m⌉:ℤ) 0).toNat := by
  by_cases h : ∀ n : ℕ, (ν:ℂ) - m + 1 ≠ -n
  · have hG1 : Gamma ((ν:ℂ) - m + 1) ≠ 0 := Complex.Gamma_ne_zero h
    have hG2 : Gamma ((ν:ℂ) + m + 1) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith [(m.cast_nonneg : (0:ℝ) ≤ m)])
    have hset : ferrersZeroSet false ν m = ferrersZeroSet false ν (-(m:ℝ)) := by
      ext x
      simp only [ferrersZeroSet, Bool.false_eq_true, ite_false, mem_ofPred_eq]
      refine and_congr_right fun hx => ?_
      rw [show (((-(m:ℝ)):ℝ):ℂ) = -((m:ℕ):ℂ) by push_cast; ring,
        ferrersP_negative_integer_order (ν:ℂ) m h hx, Complex.ofReal_natCast]
      have hc : (-1:ℂ) ^ m * Gamma ((ν:ℂ) - m + 1) / Gamma ((ν:ℂ) + m + 1) ≠ 0 :=
        div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hG1) hG2
      rw [mul_eq_zero, or_iff_right hc]
    rw [hset]
    have := ferrersP_nonpositive_order_zero_count hν (show -(m:ℝ) ≤ 0 by simp)
    rwa [abs_neg, Nat.abs_cast] at this
  · push Not at h
    obtain ⟨n, hn⟩ := h
    have hre : ν = m - 1 - n := by
      have := congrArg Complex.re hn; simp at this; linarith
    have hmn : n + 1 ≤ m := by
      have : (n:ℝ) < m := by linarith
      exact_mod_cast this
    obtain ⟨x, hx, hne⟩ := hnondeg
    exfalso
    apply hne
    have hj : (ν:ℂ) = ((m - 1 - n : ℕ) : ℂ) := by
      rw [hre]; push_cast [Nat.cast_sub (show n ≤ m - 1 by omega),
          Nat.cast_sub (show 1 ≤ m by omega)]
      ring
    rw [hj]
    exact ferrersP_order_gt_degree _ _ (by omega) hx

/-- Integer-degree case excludes the identically zero solution when integral order exceeds degree.
-/
theorem ferrersP_nat_degree_zero_count (n : ℕ) (μ : ℝ)
    (hnondeg : ∃ x ∈ Ioo (-1:ℝ) 1, ferrersP n μ x ≠ 0) :
    Set.Finite (ferrersZeroSet false n μ) ∧
        (ferrersZeroSet false n μ).ncard=(max (⌈(n:ℝ)-|μ|⌉:ℤ) 0).toNat := by
  have hn : (-1/2 : ℝ) ≤ n := by linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
  rcases le_or_gt μ 0 with hμ | hμ
  · exact ferrersP_nonpositive_order_zero_count hn hμ
  rw [abs_of_pos hμ]
  by_cases hint : ∃ m : ℕ, μ = m
  · obtain ⟨m, rfl⟩ := hint
    refine FerrersZeros.posInt_zero_count hn m ?_
    obtain ⟨x, hx, hne⟩ := hnondeg
    exact ⟨x, hx, by simpa [Complex.ofReal_natCast] using hne⟩
  push Not at hint
  have hnint : ∀ k : ℤ, μ ≠ k := fun k hk => by
    have hk0 : 0 ≤ k := by
      by_contra h; push Not at h
      have : (k:ℝ) < 0 := by exact_mod_cast h
      linarith
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    exact hint m (by simpa using hk)
  have hplus : LegendreQRegular ((n:ℝ):ℂ) (μ:ℂ) := fun k hk => by
    have := congrArg Complex.re hk; simp at this; linarith [(k.cast_nonneg : (0:ℝ) ≤ k)]
  have hminus : LegendreQRegular ((n:ℝ):ℂ) (-(μ:ℂ)) := fun k hk => by
    have := congrArg Complex.re hk; simp at this
    exact hnint (n + k + 1) (by push_cast; linarith)
  have hA : Complex.sin ((((n:ℝ):ℂ) - μ) * π) / Gamma (((n:ℝ):ℂ) + μ + 1) ≠ 0 := by
    refine div_ne_zero (fun h0 => ?_) (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h0
    have hk' : (((n:ℝ) - μ : ℝ) : ℂ) = (k : ℂ) := by
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast
      exact mul_right_cancel₀ hπ hk
    have : (n:ℝ) - μ = k := by exact_mod_cast hk'
    exact hnint (n - k) (by push_cast; linarith)
  have hB : Complex.sin ((μ:ℂ) * π) / Gamma (((n:ℝ):ℂ) - μ + 1) ≠ 0 := by
    refine div_ne_zero (fun h0 => ?_) (Complex.Gamma_ne_zero fun k hk => ?_)
    · obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h0
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have : (μ : ℂ) = k := mul_right_cancel₀ hπ hk
      exact hnint k (by exact_mod_cast this)
    · have := congrArg Complex.re hk; simp at this
      exact hnint (n + k + 1) (by push_cast; linarith)
  have hiff : ∀ x ∈ Ioo (-1:ℝ) 1, ferrersP ((n:ℝ):ℂ) (μ:ℂ) x = 0 ↔
      ferrersP ((n:ℝ):ℂ) ((-μ:ℝ):ℂ) (-x) = 0 := by
    intro x hx
    have h7 := ferrersP_eq_ferrersP_neg_order_reflection ((n:ℝ):ℂ) (μ:ℂ) hplus hminus hx
    rw [show ((n:ℝ):ℂ) * π = (n:ℂ) * π by push_cast; ring, Complex.sin_nat_mul_pi, zero_div,
      zero_mul, zero_sub] at h7
    rw [show ((-μ:ℝ):ℂ) = -(μ:ℂ) by push_cast; ring]
    constructor
    · intro h0
      rw [h0, mul_zero, eq_comm, neg_eq_zero] at h7
      exact (mul_eq_zero.mp h7).resolve_left hB
    · intro h0
      rw [h0, mul_zero, neg_zero] at h7
      exact (mul_eq_zero.mp h7).resolve_left hA
  have hset : ferrersZeroSet false n μ = (fun x => -x) '' ferrersZeroSet false n (-μ) := by
    ext x
    simp only [ferrersZeroSet, Bool.false_eq_true, ite_false, mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨hx, h0⟩
      refine ⟨-x, ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, (hiff x hx).1 h0⟩, neg_neg x⟩
    · rintro ⟨y, ⟨hy, h0⟩, rfl⟩
      have hy' : -y ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      refine ⟨hy', (hiff (-y) hy').2 ?_⟩
      rwa [neg_neg]
  have h := ferrersP_nonpositive_order_zero_count hn (show -μ ≤ 0 by linarith)
  rw [abs_neg, abs_of_pos hμ] at h
  rw [hset, ncard_image_of_injective _ neg_injective]
  exact ⟨h.1.image _, h.2⟩

/-- Real form of a Wronskian identity `W{F, G} = c/(1-x²)` for real-valued `F`, `G`. -/
theorem FerrersZeros.real_wronskian {F G : ℝ → ℂ} {f f' g g' : ℝ → ℝ} {x c : ℝ}
    (hx : x ∈ Ioo (-1:ℝ) 1) (hF : F x = f x) (hF' : deriv F x = f' x) (hG : G x = g x)
    (hG' : deriv G x = g' x) (hW : ODE.wronskian F G x = (c : ℂ) / (1 - (x : ℂ) ^ 2)) :
    (1 - x ^ 2) * (f x * g' x - g x * f' x) = c := by
  unfold ODE.wronskian at hW
  rw [hF, hF', hG, hG', show (1 - (x:ℂ) ^ 2) = ((1 - x ^ 2 : ℝ) : ℂ) by push_cast; ring] at hW
  have h : f x * g' x - g x * f' x = c / (1 - x ^ 2) := by exact_mod_cast hW
  have hne : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  rw [h]; field_simp

/-- The real data of `x ↦ 𝖯^{-μ}_ν(-x)`. -/
theorem FerrersZeros.reflect_data (ν μ : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    (fun t => ferrersP ν (-μ:ℝ) (-t)) x = ((ferrersP ν (-μ:ℝ) (-x)).re : ℂ) ∧
      deriv (fun t => ferrersP ν (-μ:ℝ) (-t)) x =
        ((-(deriv (ferrersP ν (-μ:ℝ)) (-x)).re : ℝ) : ℂ) := by
  have hx' : -x ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨e0, e1⟩ := LegendreSturm.ferrersP_real_data ν (-μ) hx'
  refine ⟨e0, ?_⟩
  rw [deriv_comp_neg, e1]; simp

/-- The sign of `sin(xπ)` for nonintegral `x` is `(-1)^⌊x⌋`. -/
theorem FerrersZeros.sin_sign {x : ℝ} (hx : ∀ n : ℤ, x ≠ n) : 0 < (-1:ℝ) ^ ⌊x⌋ *
    Real.sin (x * π) := by
  have hd : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) (fun h => hx ⌊x⌋ (by
    rw [Int.fract] at h; linarith))
  have hd1 : Int.fract x < 1 := Int.fract_lt_one x
  have e : x * π = Int.fract x * π + ⌊x⌋ * π := by rw [Int.fract]; ring
  rw [e, Real.sin_add_int_mul_pi, ← mul_assoc, ← zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0),
    ← two_mul, zpow_mul]
  norm_num
  exact Real.sin_pos_of_pos_of_lt_pi (mul_pos hd Real.pi_pos) (by nlinarith [Real.pi_pos])

/-- The extra-zero rule of DLMF 14.16(ii) as a parity condition. -/
theorem FerrersZeros.extra_iff {ν μ : ℝ} (hνn : ∀ n : ℤ, ν ≠ n)
    (hμn : ∀ n : ℤ, μ ≠ n) (hμ : 0 < μ) :
    ferrersPExtraZero ν μ = true ↔ Even (max ⌈ν - μ⌉ 0 + ⌊μ⌋ + ⌊ν⌋) := by
  have ha0 : 0 < ν - ⌊ν⌋ := lt_of_le_of_ne (by linarith [Int.floor_le ν])
    (fun h => hνn ⌊ν⌋ (by linarith))
  have ha1 : ν - ⌊ν⌋ < 1 := by linarith [Int.lt_floor_add_one ν]
  have hb0 : 0 < μ - ⌊μ⌋ := lt_of_le_of_ne (by linarith [Int.floor_le μ])
    (fun h => hμn ⌊μ⌋ (by linarith))
  have hb1 : μ - ⌊μ⌋ < 1 := by linarith [Int.lt_floor_add_one μ]
  simp only [ferrersPExtraZero, legendreFractionalPart, decide_eq_true_eq, hμ, true_and]
  generalize ⌊ν⌋ = n at *
  generalize ⌊μ⌋ = m at *
  rcases le_or_gt m n with hmn | hnm
  · by_cases hab : ν - n ≤ μ - m
    · have hc : ⌈ν - μ⌉ = n - m := by
        rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
      rw [hc, max_eq_left (by omega)]
      simp only [hmn, hab, and_self, true_or, true_iff, Int.even_iff]
      omega
    · push Not at hab
      have hc : ⌈ν - μ⌉ = n - m + 1 := by
        rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
      rw [hc, max_eq_left (by omega)]
      have : ¬ (n < m) := not_lt.mpr hmn
      simp only [not_le.mpr hab, and_false, this, false_and, or_false, false_iff, Int.even_iff]
      omega
  · have hneg : ν - μ < 0 := by
      have h1 : (n:ℝ) + 1 ≤ m := by exact_mod_cast hnm
      linarith
    have hc : ⌈ν - μ⌉ ≤ 0 := Int.ceil_le.mpr (by push_cast; linarith)
    rw [max_eq_right hc]
    simp only [not_le.mpr hnm, false_and, false_or, hnm, true_and, Int.even_iff]
    omega

/-- Nonintegral parameter zero count from DLMF 14.16(ii). -/
theorem ferrersP_zero_count {ν μ : ℝ} (hν : -1/2 ≤ ν) (hνn : ∀ n : ℤ, ν ≠ n)
    (hμn : ∀ n : ℤ, μ ≠ n) :
    Set.Finite (ferrersZeroSet false ν μ) ∧
        (ferrersZeroSet false ν μ).ncard=(max (⌈ν-|μ|⌉:ℤ) 0).toNat+(if ferrersPExtraZero ν μ then
        1 else 0) := by
  rcases le_or_gt μ 0 with hμ | hμ
  · have h := ferrersP_nonpositive_order_zero_count hν hμ
    have : ferrersPExtraZero ν μ = false := by simp [ferrersPExtraZero, not_lt.mpr hμ]
    rw [this]; simpa using h
  rw [abs_of_pos hμ, FerrersZeros.ferrersZeroSet_false]
  set y : ℝ → ℝ := fun x => (ferrersP ν μ x).re with hy
  set yd : ℝ → ℝ := fun x => (deriv (ferrersP ν μ) x).re with hyd
  set u : ℝ → ℝ := fun x => (ferrersP ν (-μ:ℝ) x).re
  set u' : ℝ → ℝ := fun x => (deriv (ferrersP ν (-μ:ℝ)) x).re
  have hsμ := FerrersZeros.sin_sign hμn
  have hsν := FerrersZeros.sin_sign hνn
  have hsμ0 : Real.sin (μ * π) ≠ 0 := fun h => by rw [h, mul_zero] at hsμ; exact lt_irrefl _ hsμ
  have hsν0 : Real.sin (ν * π) ≠ 0 := fun h => by rw [h, mul_zero] at hsν; exact lt_irrefl _ hsν
  have hc₁ : 2 * Real.sin (μ * π) / π ≠ 0 :=
      div_ne_zero (mul_ne_zero two_ne_zero hsμ0) Real.pi_ne_zero
  have hc₂ : 2 * Real.sin (ν * π) / π ≠ 0 :=
      div_ne_zero (mul_ne_zero two_ne_zero hsν0) Real.pi_ne_zero
  have hW₁ : ∀ x ∈ Ioo (-1:ℝ) 1, (1 - x ^ 2) * (u x * yd x - y x * u' x) =
      2 * Real.sin (μ * π) / π := fun x hx => by
    refine FerrersZeros.real_wronskian hx (LegendreSturm.ferrersP_real_data ν (-μ) hx).1
      (LegendreSturm.ferrersP_real_data ν (-μ) hx).2 (LegendreSturm.ferrersP_real_data ν μ hx).1
          (LegendreSturm.ferrersP_real_data ν μ hx).2 ?_
    have h := wronskian_ferrersP_neg_order_ferrersP (ν:ℂ) (μ:ℂ) hx
    rw [show -(μ:ℂ) = ((-μ:ℝ):ℂ) by push_cast; ring] at h
    rw [h]; push_cast; rw [div_div]
  have hW₂ : ∀ x ∈ Ioo (-1:ℝ) 1, (1 - x ^ 2) * (u (-x) * yd x -
      y x * -u' (-x)) = 2 * Real.sin (ν * π) / π := fun x hx => by
    refine FerrersZeros.real_wronskian (f := fun t => u (-t)) (f' := fun t => -u' (-t)) hx
      (FerrersZeros.reflect_data ν μ hx).1 (FerrersZeros.reflect_data ν μ hx).2
      (LegendreSturm.ferrersP_real_data ν μ hx).1 (LegendreSturm.ferrersP_real_data ν μ hx).2 ?_
    have h := ZeroCount.wronskian_ferrersP_reflect_ferrersP (ν:ℂ) (μ:ℂ) hx
    rw [show -(μ:ℂ) = ((-μ:ℝ):ℂ) by push_cast; ring] at h
    rw [h]; push_cast; rw [div_div]
  have hfd : ∀ x ∈ Ioo (-1:ℝ) 1, HasDerivAt y (yd x) x :=
    fun x hx => (LegendreSturm.ferrersP_solution ν μ hx).1
  have hsimp : ∀ x ∈ Ioo (-1:ℝ) 1, y x = 0 → yd x ≠ 0 := fun x hx h0 h1 => by
    have := hW₁ x hx; rw [h0, h1] at this; simp at this; exact hc₁ this.symm
  obtain ⟨hfin, hlo, hhi⟩ := ZeroCount.ferrers_count_bounds hμ.le hν hfd hc₁ hW₁
  have hpar := ZeroCount.ferrers_parity hμ.le hfd hsimp hfin hc₁ hc₂ hW₁ hW₂
  refine ⟨hfin, ?_⟩
  set n := {x | x ∈ Ioo (-1:ℝ) 1 ∧ y x = 0}.ncard
  have hN : ((max ⌈ν - μ⌉ 0).toNat : ℤ) = max ⌈ν - μ⌉ 0 := Int.toNat_of_nonneg (le_max_right _ _)
  set N := (max ⌈ν - μ⌉ 0).toNat
  -- the parity: `n + ⌊μ⌋ + ⌊ν⌋` is odd
  have hodd : Odd ((n : ℤ) + ⌊μ⌋ + ⌊ν⌋) := by
    rcases Int.even_or_odd ((n : ℤ) + ⌊μ⌋ + ⌊ν⌋) with he | ho
    · exfalso
      have h1 := he.neg_one_zpow (α := ℝ)
      rw [zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_natCast] at h1
      have hπ : 0 < π := Real.pi_pos
      have hX : 0 < -(Real.sin (μ * π) * Real.sin (ν * π) * (-1) ^ n) := by
        have e : -(2 * Real.sin (μ * π) / π * (2 * Real.sin (ν * π) / π)) * (-1) ^ n =
            4 / π ^ 2 * -(Real.sin (μ * π) * Real.sin (ν * π) * (-1) ^ n) := by
          field_simp; ring
        rw [e] at hpar
        exact pos_of_mul_pos_right hpar (by positivity)
      have hsq : ((-1:ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have key : (-1:ℝ) ^ n * (-1) ^ ⌊μ⌋ * (-1) ^ ⌊ν⌋ *
          -(Real.sin (μ * π) * Real.sin (ν * π) * (-1) ^ n) =
          -(((-1) ^ ⌊μ⌋ * Real.sin (μ * π)) * ((-1) ^ ⌊ν⌋ * Real.sin (ν * π))) *
              ((-1:ℝ) ^ n) ^ 2 := by
        ring
      rw [hsq, mul_one, h1, one_mul] at key
      have := mul_pos hsμ hsν
      linarith
    · exact ho
  have hE := FerrersZeros.extra_iff hνn hμn hμ
  by_cases hx : ferrersPExtraZero ν μ = true
  · simp only [hx, ↓reduceIte]
    change n = N + 1
    have he := hE.mp hx
    rw [← hN] at he
    rw [Int.even_iff] at he
    rw [Int.odd_iff] at hodd
    omega
  · simp only [Bool.not_eq_true] at hx
    simp only [hx, Bool.false_eq_true, ↓reduceIte]
    change n = N + 0
    have he : ¬ Even ((N : ℤ) + ⌊μ⌋ + ⌊ν⌋) := by
      rw [hN]; exact fun h => by have := hE.mpr h; rw [hx] at this; exact Bool.false_ne_true this
    rw [Int.even_iff] at he
    rw [Int.odd_iff] at hodd
    omega

/-! ### Real Ferrers solutions, their Wronskian, and the zeros of `𝖰_n`

On `(-1, 1)` the Ferrers functions of real parameters are real. Their Wronskian
`Γ(ν+μ+1)/(Γ(ν-μ+1)(1-x²))` (DLMF 14.2.4) has constant sign, which gives the interlacing of
zeros (`ODE.sturmCount_existsUnique_zero_between`). For `𝖰_n` the ratio `𝖰_n/𝖯_n` has
derivative at least `1/(2(1∓x))` because `|𝖯_n| ≤ 1`, so it is unbounded near `±1`, which
produces one zero next to each end.
-/

/-- A real-valued function `f : ℝ → ℂ` on an open set has real derivative there. -/
theorem FerrersZeros.hasDerivAt_re {f : ℝ → ℂ} {x : ℝ} (hd : DifferentiableAt ℝ f x)
    (hreal : ∀ᶠ y in 𝓝 x, (f y).im = 0) :
    HasDerivAt (fun y => (f y).re) (deriv f x).re x ∧ (deriv f x).im = 0 ∧
      f x = ((f x).re : ℂ) ∧ deriv f x = ((deriv f x).re : ℂ) := by
  have h := hd.hasDerivAt
  have hre : HasDerivAt (fun y => (f y).re) (deriv f x).re x := by
    have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
    simp only [Function.comp_def, Complex.reCLM_apply] at h1
    exact h1
  have him : HasDerivAt (fun y => (f y).im) (deriv f x).im x := by
    have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h
    simp only [Function.comp_def, Complex.imCLM_apply] at h1
    exact h1
  have him0 : HasDerivAt (fun y => (f y).im) 0 x :=
    (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (hreal.mono fun y hy => hy)
  have h0 : (deriv f x).im = 0 := him.unique him0
  refine ⟨hre, h0, Complex.ext (by simp) (by simpa using hreal.self_of_nhds),
      Complex.ext (by simp) (by simp [h0])⟩

/-- The real part of `𝖯^μ_ν` on `(-1, 1)`. -/
@[expose]
def FerrersZeros.reFerrersP (ν μ : ℝ) (x : ℝ) : ℝ := (ferrersP ν μ x).re

/-- The defining equation of `reFerrersP`. -/
theorem FerrersZeros.reFerrersP_def (ν μ : ℝ) (x : ℝ) :
    reFerrersP ν μ x = (ferrersP ν μ x).re := rfl
/-- The real part of the derivative of `𝖯^μ_ν`. -/
@[expose]
def FerrersZeros.reDerivFerrersP (ν μ : ℝ) (x : ℝ) : ℝ := (deriv (ferrersP ν μ) x).re

/-- The defining equation of `reDerivFerrersP`. -/
theorem FerrersZeros.reDerivFerrersP_def (ν μ : ℝ) (x : ℝ) :
    reDerivFerrersP ν μ x = (deriv (ferrersP ν μ) x).re := rfl
/-- The real part of `𝖰^μ_ν` on `(-1, 1)`. -/
@[expose]
def FerrersZeros.reFerrersQ (ν μ : ℝ) (x : ℝ) : ℝ := (ferrersQ ν μ x).re

/-- The defining equation of `reFerrersQ`. -/
theorem FerrersZeros.reFerrersQ_def (ν μ : ℝ) (x : ℝ) :
    reFerrersQ ν μ x = (ferrersQ ν μ x).re := rfl
/-- The real part of the derivative of `𝖰^μ_ν`. -/
@[expose]
def FerrersZeros.reDerivFerrersQ (ν μ : ℝ) (x : ℝ) : ℝ := (deriv (ferrersQ ν μ) x).re

/-- The defining equation of `reDerivFerrersQ`. -/
theorem FerrersZeros.reDerivFerrersQ_def (ν μ : ℝ) (x : ℝ) :
    reDerivFerrersQ ν μ x = (deriv (ferrersQ ν μ) x).re := rfl

/-- Every point of `(-1, 1)` has a neighbourhood contained in `(-1, 1)`. -/
theorem FerrersZeros.eventually_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) : ∀ᶠ y in 𝓝 x, y ∈
    Ioo (-1:ℝ) 1 :=
  Ioo_mem_nhds hx.1 hx.2

/-- For real `ν, μ` and `x ∈ (-1, 1)`, `ferrersP ν μ` and its derivative at `x` are the real numbers
`FerrersZeros.reFerrersP ν μ x` and `FerrersZeros.reDerivFerrersP ν μ x`, and
`FerrersZeros.reFerrersP ν μ` has derivative `FerrersZeros.reDerivFerrersP ν μ x` at `x`. -/
theorem FerrersZeros.ferrersP_data (ν μ : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (FerrersZeros.reFerrersP ν μ) (FerrersZeros.reDerivFerrersP ν μ x) x ∧
      ferrersP ν μ x = (FerrersZeros.reFerrersP ν μ x : ℂ) ∧ deriv (ferrersP ν μ) x =
          (FerrersZeros.reDerivFerrersP ν μ x : ℂ) := by
  obtain ⟨h1, -, h3, h4⟩ := FerrersZeros.hasDerivAt_re ((ferrersP_isFerrersSolution ν μ x hx).1)
    ((FerrersZeros.eventually_mem_Ioo hx).mono fun y hy => ferrersP_real ν μ hy)
  exact ⟨h1, h3, h4⟩

/-- For real `ν, μ` and `x ∈ (-1, 1)`, `ferrersQ ν μ` and its derivative
at `x` are the real numbers `FerrersZeros.reFerrersQ ν μ x` and
`FerrersZeros.reDerivFerrersQ ν μ x`, and `FerrersZeros.reFerrersQ ν μ` has derivative
`FerrersZeros.reDerivFerrersQ ν μ x` at `x`. -/
theorem FerrersZeros.ferrersQ_data {ν μ : ℝ} {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (FerrersZeros.reFerrersQ ν μ) (FerrersZeros.reDerivFerrersQ ν μ x) x ∧
      ferrersQ ν μ x = (FerrersZeros.reFerrersQ ν μ x : ℂ) ∧ deriv (ferrersQ ν μ) x =
          (FerrersZeros.reDerivFerrersQ ν μ x : ℂ) := by
  obtain ⟨h1, -, h3, h4⟩ := FerrersZeros.hasDerivAt_re ((ferrersQ_isFerrersSolution ν μ x hx).1)
    ((FerrersZeros.eventually_mem_Ioo hx).mono fun y hy => ferrersQ_real ν μ hy)
  exact ⟨h1, h3, h4⟩

/-- The real Wronskian of `𝖯^μ_ν` and `𝖰^μ_ν` (DLMF 14.2.4). -/
theorem FerrersZeros.wronskian {ν μ : ℝ} (hr : LegendreQRegular ν μ) {x : ℝ}
    (hx : x ∈ Ioo (-1:ℝ) 1) :
    FerrersZeros.reFerrersP ν μ x * FerrersZeros.reDerivFerrersQ ν μ x -
        FerrersZeros.reFerrersQ ν μ x * FerrersZeros.reDerivFerrersP ν μ x =
      Real.Gamma (ν + μ + 1) / Real.Gamma (ν - μ + 1) / (1 - x ^ 2) := by
  have hW := wronskian_ferrersP_ferrersQ ν μ hr hx
  unfold ODE.wronskian at hW
  rw [(FerrersZeros.ferrersP_data ν μ hx).2.1, (FerrersZeros.ferrersP_data ν μ hx).2.2,
      (FerrersZeros.ferrersQ_data hx).2.1,
    (FerrersZeros.ferrersQ_data hx).2.2,
    show (ν : ℂ) + μ + 1 = ((ν + μ + 1 : ℝ) : ℂ) by push_cast; ring,
    show (ν : ℂ) - μ + 1 = ((ν - μ + 1 : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    show (1 - (x : ℂ) ^ 2) = ((1 - x ^ 2 : ℝ) : ℂ) by push_cast; ring] at hW
  rw [div_div]
  exact_mod_cast hW

section NatDegree

variable (n : ℕ)

/-- A natural degree `n` with order `0` satisfies `LegendreQRegular n 0`. -/
theorem FerrersZeros.nat_regular : LegendreQRegular ((n : ℝ) : ℂ) ((0 : ℝ) : ℂ) := fun k h => by
  have := congrArg re h
  simp at this
  linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

/-- The Wronskian of `P_n` and `Q_n` is `1/(1-x²)`. -/
theorem FerrersZeros.nat_wronskian {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    FerrersZeros.reFerrersP n 0 x * FerrersZeros.reDerivFerrersQ n 0 x -
        FerrersZeros.reFerrersQ n 0 x * FerrersZeros.reDerivFerrersP n 0 x = 1 / (1 - x ^ 2) := by
  rw [FerrersZeros.wronskian (FerrersZeros.nat_regular n) hx, add_zero, sub_zero,
    div_self (Real.Gamma_pos_of_pos (by positivity)).ne']

/-- On `(-1, 1)`, the real part `FerrersZeros.reFerrersP n 0 t` of `𝖯_n(t)` equals the Legendre
polynomial `legendrePolynomialP n t`. -/
theorem FerrersZeros.nat_reFerrersP_eq {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) :
    (FerrersZeros.reFerrersP n 0 t : ℂ) = DLMF.OrthogonalPolynomials.legendrePolynomialP n t := by
  rw [← (FerrersZeros.ferrersP_data n 0 ht).2.1, ← ferrersP_nat_polynomial n ht]
  push_cast; rfl

/-- On `(-1, 1)`, `|𝖯_n(t)| ≤ 1` for the Legendre polynomial `𝖯_n = FerrersZeros.reFerrersP n 0`. -/
theorem FerrersZeros.nat_reFerrersP_abs_le {t : ℝ}
    (ht : t ∈ Ioo (-1:ℝ) 1) : |FerrersZeros.reFerrersP n 0 t| ≤ 1 := by
  have h := DLMF.OrthogonalPolynomials.norm_legendrePolynomialP_le_one n
    (x := t) (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)
  rwa [← FerrersZeros.nat_reFerrersP_eq n ht, norm_real, Real.norm_eq_abs] at h

/-- The derivative of `Q_n / P_n` and its lower bounds near `±1`. -/
theorem FerrersZeros.nat_ratio {y : ℝ} (hy : y ∈ Ioo (-1:ℝ) 1)
    (hp : FerrersZeros.reFerrersP n 0 y ≠ 0) :
    HasDerivAt (fun t => FerrersZeros.reFerrersQ n 0 t / FerrersZeros.reFerrersP n 0 t)
      ((FerrersZeros.reDerivFerrersQ n 0 y * FerrersZeros.reFerrersP n 0 y -
          FerrersZeros.reFerrersQ n 0 y * FerrersZeros.reDerivFerrersP n 0 y) /
          FerrersZeros.reFerrersP n 0 y ^ 2) y ∧
    1 / 2 / (1 - y) ≤
      (FerrersZeros.reDerivFerrersQ n 0 y * FerrersZeros.reFerrersP n 0 y -
          FerrersZeros.reFerrersQ n 0 y * FerrersZeros.reDerivFerrersP n 0 y) /
          FerrersZeros.reFerrersP n 0 y ^ 2 ∧
    1 / 2 / (y - -1) ≤
      (FerrersZeros.reDerivFerrersQ n 0 y * FerrersZeros.reFerrersP n 0 y -
          FerrersZeros.reFerrersQ n 0 y * FerrersZeros.reDerivFerrersP n 0 y) /
          FerrersZeros.reFerrersP n 0 y ^ 2 := by
  refine ⟨HasDerivAt.fun_div (FerrersZeros.ferrersQ_data hy).1
    (FerrersZeros.ferrersP_data n 0 hy).1 hp,
    ?_⟩
  have hW := FerrersZeros.nat_wronskian n hy
  have e : FerrersZeros.reDerivFerrersQ n 0 y * FerrersZeros.reFerrersP n 0 y -
      FerrersZeros.reFerrersQ n 0 y * FerrersZeros.reDerivFerrersP n 0 y = 1 / (1 - y ^ 2) := by
    rw [← hW]; ring
  rw [e]
  have h1 : 0 < 1 - y := by linarith [hy.2]
  have h2 : 0 < 1 + y := by linarith [hy.1]
  have hp2 : 0 < FerrersZeros.reFerrersP n 0 y ^ 2 := by positivity
  have hp1 : FerrersZeros.reFerrersP n 0 y ^ 2 ≤ 1 := by
    have := FerrersZeros.nat_reFerrersP_abs_le n hy
    nlinarith [abs_nonneg (FerrersZeros.reFerrersP n 0 y), sq_abs (FerrersZeros.reFerrersP n 0 y)]
  have hden : 0 < 1 - y ^ 2 := by nlinarith
  rw [div_div, div_div, show y - -1 = 1 + y by ring]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- If `𝖯_n` has no zero on `(c, 1)` with `c ∈ (-1, 1)`, then `𝖰_n(y)/𝖯_n(y) > 0` for some `y ∈ (c,
1)`. -/
theorem FerrersZeros.nat_pos_right {c : ℝ} (hc : c ∈ Ioo (-1:ℝ) 1)
    (hne : ∀ t ∈ Ioo c 1, FerrersZeros.reFerrersP n 0 t ≠ 0) :
    ∃ y ∈ Ioo c 1, 0 < FerrersZeros.reFerrersQ n 0 y / FerrersZeros.reFerrersP n 0 y := by
  have hy₀ : (c + 1) / 2 < 1 := by linarith [hc.2]
  have hsub : ∀ y ∈ Ico ((c + 1) / 2) 1, y ∈ Ioo c 1 := fun y hy =>
    ⟨by linarith [hy.1, hc.2], hy.2⟩
  have hsub' : ∀ y ∈ Ico ((c + 1) / 2) 1, y ∈ Ioo (-1:ℝ) 1 := fun y hy =>
    ⟨by linarith [hy.1, hc.1, hc.2], hy.2⟩
  obtain ⟨y, hy, hy0⟩ := ODE.sturmCount_exists_pos_of_deriv_ge hy₀ (by norm_num : (0:ℝ) < 1 / 2)
    (fun y hy => (FerrersZeros.nat_ratio n (hsub' y hy) (hne y (hsub y hy))).1)
    (fun y hy => (FerrersZeros.nat_ratio n (hsub' y hy) (hne y (hsub y hy))).2.1)
  exact ⟨y, ⟨by linarith [hy.1, hc.2], hy.2⟩, hy0⟩

/-- If `𝖯_n` has no zero on `(-1, d)` with `d ∈ (-1, 1)`, then `𝖰_n(y)/𝖯_n(y) < 0` for some `y ∈
(-1, d)`. -/
theorem FerrersZeros.nat_neg_left {d : ℝ} (hd : d ∈ Ioo (-1:ℝ) 1)
    (hne : ∀ t ∈ Ioo (-1) d, FerrersZeros.reFerrersP n 0 t ≠ 0) :
    ∃ y ∈ Ioo (-1) d, FerrersZeros.reFerrersQ n 0 y / FerrersZeros.reFerrersP n 0 y < 0 := by
  have hy₀ : -1 < (d - 1) / 2 := by linarith [hd.1]
  have hsub : ∀ y ∈ Ioc (-1) ((d - 1) / 2), y ∈ Ioo (-1) d := fun y hy =>
    ⟨hy.1, by linarith [hy.2, hd.1]⟩
  have hsub' : ∀ y ∈ Ioc (-1) ((d - 1) / 2), y ∈ Ioo (-1:ℝ) 1 := fun y hy =>
    ⟨hy.1, by linarith [hy.2, hd.1, hd.2]⟩
  obtain ⟨y, hy, hy0⟩ := ODE.sturmCount_exists_neg_of_deriv_ge hy₀ (by norm_num : (0:ℝ) < 1 / 2)
    (fun y hy => (FerrersZeros.nat_ratio n (hsub' y hy) (hne y (hsub y hy))).1)
    (fun y hy => (FerrersZeros.nat_ratio n (hsub' y hy) (hne y (hsub y hy))).2.2)
  exact ⟨y, ⟨hy.1, by linarith [hy.2, hd.1]⟩, hy0⟩

end NatDegree

end DLMF.Legendre
end
