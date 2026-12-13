/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-!
# Prescribed asymptotic sums on arbitrary regions and logarithmic sectors

Olver, *Asymptotics and Special Functions*, Chapter 1, §9, pp. 22–24.
The arbitrary-region construction need not be continuous.
The analytic construction lives in the logarithmic coordinate and keeps its sheet.
Its terms are bounded by `2 e^{p Re w} (b e^{-Re w})^n` on a slightly wider open strip, which
gives normal convergence and analyticity; the cutoff factor differs from `1` by a
super-exponentially small amount, which gives the expansion.
-/

public noncomputable section

open Filter Set Asymptotics Finset
open scoped Topology

namespace Asymptotics

/-- The cutoff radius of the `n`-th term in the arbitrary-region asymptotic sum. -/
@[expose] def invPowCutoffRadius (a : ℕ → ℂ) (n : ℕ) : ℝ := 2 ^ n * (‖a n‖ + 1)

/-- The arbitrary-region asymptotic sum: keep the `n`-th term once `‖z‖` exceeds its cutoff. -/
@[expose] def invPowCutoffSum (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ n ∈ (range (⌊‖z‖⌋₊ + 1)).filter (fun n => invPowCutoffRadius a n ≤ ‖z‖), z⁻¹ ^ n * a n

/-- The defining formula of the cutoff radius. -/
theorem invPowCutoffRadius_def (a : ℕ → ℂ) (n : ℕ) :
    invPowCutoffRadius a n = 2 ^ n * (‖a n‖ + 1) := rfl

/-- The defining finite sum of the arbitrary-region asymptotic sum. -/
theorem invPowCutoffSum_def (a : ℕ → ℂ) (z : ℂ) : invPowCutoffSum a z =
    ∑ n ∈ (range (⌊‖z‖⌋₊ + 1)).filter (fun n => invPowCutoffRadius a n ≤ ‖z‖),
      z⁻¹ ^ n * a n := rfl

/-- Termwise bound for the cutoff sum: beyond index `N`, a kept term is at most
`‖z⁻¹‖ ^ N` times `‖a N‖` (for `n = N`) or `2⁻ⁿ` (for `n > N`). -/
theorem norm_inv_pow_mul_le_of_cutoff {a : ℕ → ℂ} {z : ℂ} (hz : 1 ≤ ‖z‖) {N n : ℕ} (hn : N ≤ n)
    (hR : invPowCutoffRadius a n ≤ ‖z‖) :
    ‖z⁻¹ ^ n * a n‖ ≤ ‖z⁻¹‖ ^ N * (‖a N‖ * (if n = N then 1 else 0) + (1 / 2) ^ n) := by
  have hρ1 : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hz
  rw [norm_mul, norm_pow]
  rcases hn.eq_or_lt with rfl | hlt
  · simp only [↓reduceIte]; nlinarith [pow_nonneg (norm_nonneg z⁻¹) N, norm_nonneg (a N),
      pow_nonneg (by norm_num : (0:ℝ) ≤ 1 / 2) N]
  · simp only [hlt.ne', ↓reduceIte, mul_zero, zero_add]
    have ha : ‖a n‖ ≤ ‖z‖ * (1 / 2) ^ n := by
      unfold invPowCutoffRadius at hR
      rw [one_div_pow, mul_one_div, le_div_iff₀ (by positivity)]
      nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) n]
    have hpow : ‖z⁻¹‖ ^ n ≤ ‖z⁻¹‖ ^ N * ‖z⁻¹‖ := by
      rw [← pow_succ]; exact pow_le_pow_of_le_one (norm_nonneg _) hρ1 hlt
    calc ‖z⁻¹‖ ^ n * ‖a n‖ ≤ (‖z⁻¹‖ ^ N * ‖z⁻¹‖) * (‖z‖ * (1 / 2) ^ n) := by gcongr
      _ = ‖z⁻¹‖ ^ N * (1 / 2) ^ n := by
        rw [norm_inv]; field_simp

/-- Every coefficient sequence has an asymptotic sum on an arbitrary unbounded region.
Olver, Chapter 1, §9. No continuity is asserted. -/
theorem exists_hasAsymptoticExpansion_inv_pow_region (a : ℕ → ℂ) (S : Set ℂ) :
    ∃ f : ℂ → ℂ, HasAsymptoticExpansion (comap norm atTop ⊓ 𝓟 S)
      (fun n (z : ℂ) => z⁻¹ ^ n) a f := by
  refine ⟨invPowCutoffSum a, fun N => ?_⟩
  set C : ℝ := max 1 (∑ n ∈ range N, invPowCutoffRadius a n)
  have hev : ∀ᶠ z in comap norm atTop ⊓ 𝓟 S, C ≤ ‖z‖ :=
    mem_inf_of_left (tendsto_comap.eventually (eventually_ge_atTop C))
  refine IsBigO.of_bound (‖a N‖ + 2) (hev.mono fun z hz => ?_)
  have hz1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hz
  set s := (range (⌊‖z‖⌋₊ + 1)).filter (fun n => invPowCutoffRadius a n ≤ ‖z‖)
  have hRN : ∀ n ∈ range N, invPowCutoffRadius a n ≤ ‖z‖ := fun n hn =>
    (single_le_sum (fun i _ => by unfold invPowCutoffRadius; positivity) hn).trans
      ((le_max_right _ _).trans hz)
  have hsub : range N ⊆ s := by
    intro n hn
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)), hRN n hn⟩
    refine le_trans ?_ (hRN n hn)
    unfold invPowCutoffRadius
    have h1 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
    nlinarith [norm_nonneg (a n), pow_pos (by norm_num : (0 : ℝ) < 2) n]
  have hdiff : invPowCutoffSum a z - ∑ n ∈ range N, z⁻¹ ^ n • a n =
      ∑ n ∈ s \ range N, z⁻¹ ^ n * a n := by
    simp only [smul_eq_mul, invPowCutoffSum]
    rw [← sum_sdiff hsub, add_sub_cancel_right]
  rw [hdiff, norm_pow]
  have hgeom : ∑ n ∈ s \ range N, (1 / 2 : ℝ) ^ n ≤ 2 :=
    (sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans (filter_subset _ _))
      (fun _ _ _ => by positivity)).trans (sum_geometric_two_le _)
  have hind : ∑ n ∈ s \ range N, (if n = N then (1 : ℝ) else 0) ≤ 1 := by
    rw [sum_ite_eq']; split_ifs <;> norm_num
  calc ‖∑ n ∈ s \ range N, z⁻¹ ^ n * a n‖
      ≤ ∑ n ∈ s \ range N, ‖z⁻¹‖ ^ N * (‖a N‖ * (if n = N then 1 else 0) + (1 / 2) ^ n) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
        obtain ⟨hns, hnN⟩ := mem_sdiff.mp hn
        exact norm_inv_pow_mul_le_of_cutoff hz1 (not_lt.mp (mem_range.not.mp hnN))
          (mem_filter.mp hns).2
    _ = ‖z⁻¹‖ ^ N * (‖a N‖ * ∑ n ∈ s \ range N, (if n = N then (1 : ℝ) else 0) +
          ∑ n ∈ s \ range N, (1 / 2 : ℝ) ^ n) := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum]
    _ ≤ ‖z⁻¹‖ ^ N * (‖a N‖ * 1 + 2) := by gcongr
    _ = (‖a N‖ + 2) * ‖z⁻¹‖ ^ N := by ring

namespace PrescribedSeries

/-- The `n`-th term of the analytic cutoff construction in the logarithmic coordinate. -/
def logSectorTerm (a : ℕ → ℂ) (α β b p : ℝ) (n : ℕ) (w : ℂ) : ℂ :=
  if a n = 0 then 0 else
    a n * Complex.exp (-(n : ℂ) * w) *
      (1 - Complex.exp (-Complex.exp (p * (w - Complex.I * ((α + β) / 2))) *
        (b : ℂ) ^ n / ‖a n‖))

/-- For `Re ζ ≥ 0`, `‖1 - exp (-ζ)‖ ≤ 2 ‖ζ‖` and `‖1 - exp (-ζ)‖ ≤ 2`. -/
theorem norm_one_sub_exp_neg_le {ζ : ℂ} (h : 0 ≤ ζ.re) :
    ‖1 - Complex.exp (-ζ)‖ ≤ 2 * ‖ζ‖ ∧ ‖1 - Complex.exp (-ζ)‖ ≤ 2 := by
  have h1 : ‖Complex.exp (-ζ)‖ ≤ 1 := by
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff]; linarith
  have h2 : ‖1 - Complex.exp (-ζ)‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  refine ⟨?_, h2⟩
  rcases le_or_gt ‖ζ‖ 1 with hz | hz
  · rw [norm_sub_rev]
    simpa only [norm_neg] using Complex.norm_exp_sub_one_le (x := -ζ) (by rwa [norm_neg])
  · linarith

/-- The real part of the cutoff exponent. -/
theorem re_exp_mul_sub (p α β : ℝ) (w : ℂ) :
    (Complex.exp (p * (w - Complex.I * ((α + β) / 2)))).re =
      Real.exp (p * w.re) * Real.cos (p * (w.im - (α + β) / 2)) := by
  rw [Complex.exp_re]
  congr 2 <;> simp [mul_sub]

/-- The norm of the cutoff exponent. -/
theorem norm_exp_mul_sub (p α β : ℝ) (w : ℂ) :
    ‖Complex.exp (p * (w - Complex.I * ((α + β) / 2)))‖ = Real.exp (p * w.re) := by
  rw [Complex.norm_exp]
  congr 1
  simp

/-- The norm of `exp (-n w)`. -/
theorem norm_exp_neg_nat_mul (n : ℕ) (w : ℂ) :
    ‖Complex.exp (-(n : ℂ) * w)‖ = Real.exp (-n * w.re) := by
  rw [Complex.norm_exp]
  congr 1
  simp

/-- The two termwise bounds where the cutoff exponent has nonnegative real part. -/
theorem norm_logSectorTerm_le (a : ℕ → ℂ) {α β b p : ℝ} (hb : 0 ≤ b) (n : ℕ) {w : ℂ}
    (hcos : 0 ≤ Real.cos (p * (w.im - (α + β) / 2))) :
    ‖logSectorTerm a α β b p n w‖ ≤ 2 * Real.exp (p * w.re) * (b * Real.exp (-w.re)) ^ n ∧
      ‖logSectorTerm a α β b p n w‖ ≤ 2 * ‖a n‖ * Real.exp (-n * w.re) := by
  unfold logSectorTerm
  split_ifs with ha
  · simp only [norm_zero]; constructor <;> positivity
  set ζ : ℂ := Complex.exp (p * (w - Complex.I * ((α + β) / 2))) * ((b ^ n / ‖a n‖ : ℝ) : ℂ)
  have hζ : -Complex.exp (p * (w - Complex.I * ((α + β) / 2))) * (b : ℂ) ^ n / ‖a n‖ = -ζ := by
    simp only [ζ]; push_cast; ring
  have hre : 0 ≤ ζ.re := by
    rw [Complex.re_mul_ofReal, re_exp_mul_sub]; positivity
  have hnorm : ‖ζ‖ = Real.exp (p * w.re) * (b ^ n / ‖a n‖) := by
    rw [norm_mul, norm_exp_mul_sub, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hζ, norm_mul, norm_mul, norm_exp_neg_nat_mul]
  obtain ⟨h1, h2⟩ := norm_one_sub_exp_neg_le hre
  constructor
  · calc ‖a n‖ * Real.exp (-n * w.re) * ‖1 - Complex.exp (-ζ)‖
        ≤ ‖a n‖ * Real.exp (-n * w.re) * (2 * ‖ζ‖) := by gcongr
      _ = 2 * Real.exp (p * w.re) * (b * Real.exp (-w.re)) ^ n := by
        rw [hnorm, mul_pow, ← Real.exp_nat_mul]
        field_simp
  · calc ‖a n‖ * Real.exp (-n * w.re) * ‖1 - Complex.exp (-ζ)‖
        ≤ ‖a n‖ * Real.exp (-n * w.re) * 2 := by gcongr
      _ = _ := by ring

/-- The difference between the cutoff term and the plain term is super-exponentially small
where the cosine of the rotated angle is at least `c`. -/
theorem norm_logSectorTerm_sub_le (a : ℕ → ℂ) {α β b p c : ℝ} (hb : 0 ≤ b)
    (n : ℕ) {w : ℂ} (hw : 0 ≤ w.re) (hcos : c ≤ Real.cos (p * (w.im - (α + β) / 2))) :
    ‖logSectorTerm a α β b p n w - a n * Complex.exp (-(n : ℂ) * w)‖ ≤
      ‖a n‖ * Real.exp (-(Real.exp (p * w.re) * c * b ^ n / ‖a n‖)) := by
  unfold logSectorTerm
  split_ifs with ha
  · simp [ha]
  set ζ : ℂ := Complex.exp (p * (w - Complex.I * ((α + β) / 2))) * ((b ^ n / ‖a n‖ : ℝ) : ℂ)
  have hζ : -Complex.exp (p * (w - Complex.I * ((α + β) / 2))) * (b : ℂ) ^ n / ‖a n‖ = -ζ := by
    simp only [ζ]; push_cast; ring
  rw [hζ, show a n * Complex.exp (-(n : ℂ) * w) * (1 - Complex.exp (-ζ)) -
      a n * Complex.exp (-(n : ℂ) * w) = -(a n * Complex.exp (-(n : ℂ) * w) * Complex.exp (-ζ))
      by ring, norm_neg, norm_mul, norm_mul, norm_exp_neg_nat_mul, Complex.norm_exp,
    Complex.neg_re, Complex.re_mul_ofReal, re_exp_mul_sub]
  have he : Real.exp (-n * w.re) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : (0 : ℝ) ≤ n * w.re := by positivity
    linarith)
  have hle : Real.exp (p * w.re) * c * b ^ n / ‖a n‖ ≤
      Real.exp (p * w.re) * Real.cos (p * (w.im - (α + β) / 2)) * (b ^ n / ‖a n‖) := by
    rw [mul_div_assoc]; gcongr
  calc _ ≤ ‖a n‖ * 1 * Real.exp (-(Real.exp (p * w.re) * c * b ^ n / ‖a n‖)) := by gcongr
    _ = _ := by ring


/-- An exponential beats a linear function: `N x ≤ exp (p x) κ` once `x ≥ 2 N / (κ p²)`. -/
theorem nat_mul_le_exp_mul {N : ℕ} {κ p x : ℝ} (hκ : 0 < κ) (hp : 0 < p) (hx : 0 ≤ x)
    (hX : 2 * N / (κ * p ^ 2) ≤ x) : N * x ≤ Real.exp (p * x) * κ := by
  have h1 := Real.quadratic_le_exp_of_nonneg (mul_nonneg hp.le hx)
  rw [div_le_iff₀ (by positivity)] at hX
  have h2 : (p * x) ^ 2 / 2 * κ ≤ Real.exp (p * x) * κ := by
    gcongr; nlinarith [mul_nonneg hp.le hx]
  nlinarith


/-- On the closed strip `α ≤ Im w ≤ β`, the rotated cosine `cos (p (Im w - (α + β) / 2))` is at
least `cos (p (β - α) / 2)`, for `p > 0`. -/
theorem cos_half_width_le_cos {α β p : ℝ} (hp : 0 < p) (hpangle : p * (β - α) < Real.pi)
    {w : ℂ} (hw : w.im ∈ Icc α β) :
    Real.cos (p * (β - α) / 2) ≤ Real.cos (p * (w.im - (α + β) / 2)) := by
  rw [← Real.cos_abs (p * (w.im - (α + β) / 2))]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ?_
  rw [abs_le]; constructor <;> nlinarith [hw.1, hw.2]

/-- The cutoff terms are summable locally uniformly on any open set `U` in the half-plane
`Re w > log R` on which the rotated cosine `cos (p (Im w - (α + β) / 2))` is nonnegative,
provided `0 < b < R`: on a compact subset they are bounded by a geometric sequence. -/
theorem summableLocallyUniformlyOn_logSectorTerm (a : ℕ → ℂ) {α β R b p : ℝ} (hR : 0 < R)
    (hb : 0 < b) (hbR : b < R) (hp : 0 ≤ p) {U : Set ℂ} (hUopen : IsOpen U)
    (hUre : ∀ w ∈ U, Real.log R < w.re)
    (hcosU : ∀ w ∈ U, 0 ≤ Real.cos (p * (w.im - (α + β) / 2))) :
    SummableLocallyUniformlyOn (logSectorTerm a α β b p) U := by
  refine SummableLocallyUniformlyOn_of_locally_bounded hUopen fun K hKU hK => ?_
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 0, summable_zero, fun n k hk => hk.elim⟩
  obtain ⟨w₀, hw₀, hmin⟩ := hK.exists_isMinOn hne Complex.continuous_re.continuousOn
  obtain ⟨w₁, -, hmax⟩ := hK.exists_isMaxOn hne Complex.continuous_re.continuousOn
  have hr1 : b * Real.exp (-w₀.re) < 1 := by
    refine lt_of_lt_of_le ?_ ((div_lt_one hR).2 hbR).le
    rw [div_eq_mul_inv, ← Real.exp_log hR, ← Real.exp_neg]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith [hUre w₀ (hKU hw₀)])) hb
  refine ⟨fun n => 2 * Real.exp (p * w₁.re) * (b * Real.exp (-w₀.re)) ^ n,
    (summable_geometric_of_lt_one (by positivity) hr1).mul_left _, fun n k hk => ?_⟩
  refine (norm_logSectorTerm_le a hb.le n (hcosU k (hKU hk))).1.trans ?_
  have hkm : w₀.re ≤ k.re := hmin hk
  have hkM : k.re ≤ w₁.re := hmax hk
  dsimp only
  gcongr

/-- Along a filter on which `Re w → ∞` inside the closed strip `α ≤ Im w ≤ β`, the cutoff
term differs from the plain term `a n e^{-n w}` by `O(e^{-N w})` for every `N`: the
difference is super-exponentially small. -/
theorem isBigO_logSectorTerm_sub (a : ℕ → ℂ) {α β b p : ℝ} (hαβ : α < β) (hb : 0 < b)
    (hp : 0 < p) (hpangle : p * (β - α) < Real.pi) {l : Filter ℂ}
    (hge : ∀ X : ℝ, ∀ᶠ w in l, X ≤ w.re) (him : ∀ᶠ w in l, w.im ∈ Icc α β) (n N : ℕ) :
    (fun w => logSectorTerm a α β b p n w - a n * Complex.exp (-(n : ℂ) * w)) =O[l]
      (fun w => Complex.exp (-(N : ℂ) * w)) := by
  by_cases ha : a n = 0
  · simp only [logSectorTerm, ha, ↓reduceIte, zero_mul, sub_zero]
    exact isBigO_zero _ _
  set c := Real.cos (p * (β - α) / 2)
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by linarith⟩
  have hκ : 0 < c * b ^ n / ‖a n‖ := by
    have := norm_pos_iff.mpr ha; positivity
  refine IsBigO.of_bound ‖a n‖ ?_
  filter_upwards [hge 0, him, hge (2 * N / (c * b ^ n / ‖a n‖ * p ^ 2))] with w hx0 hw hwX
  refine (norm_logSectorTerm_sub_le a hb.le n hx0
    (cos_half_width_le_cos hp hpangle hw)).trans ?_
  rw [norm_exp_neg_nat_mul]
  have := nat_mul_le_exp_mul hκ hp hx0 hwX
  gcongr
  have h2 : Real.exp (p * w.re) * c * b ^ n / ‖a n‖ =
      Real.exp (p * w.re) * (c * b ^ n / ‖a n‖) := by ring
  rw [h2]
  linarith

/-- Along a filter on which `Re w ≥ 0` eventually inside the closed strip `α ≤ Im w ≤ β`, the
cutoff term of index `N + k` is `O(e^{-N w})`. -/
theorem isBigO_logSectorTerm_add (a : ℕ → ℂ) {α β b p : ℝ} (hαβ : α < β) (hb : 0 < b)
    (hp : 0 < p) (hpangle : p * (β - α) < Real.pi) {l : Filter ℂ}
    (hge : ∀ᶠ w in l, 0 ≤ w.re) (him : ∀ᶠ w in l, w.im ∈ Icc α β) (N k : ℕ) :
    logSectorTerm a α β b p (N + k) =O[l] (fun w => Complex.exp (-(N : ℂ) * w)) := by
  have hc : 0 < Real.cos (p * (β - α) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by linarith⟩
  refine IsBigO.of_bound (2 * ‖a (N + k)‖) ?_
  filter_upwards [hge, him] with w hx0 hw
  refine (norm_logSectorTerm_le a hb.le (N + k)
    (hc.le.trans (cos_half_width_le_cos hp hpangle hw))).2.trans ?_
  rw [norm_exp_neg_nat_mul]
  gcongr
  nlinarith

/-- Along a filter on which `Re w → ∞` inside the closed strip `α ≤ Im w ≤ β`, the tail
`∑_{j} T_{j + N + ⌈p⌉}(w)` of the cutoff series is `O(e^{-N w})`, when `0 < b < R`. -/
theorem isBigO_tsum_logSectorTerm_tail (a : ℕ → ℂ) {α β R b p : ℝ} (hαβ : α < β) (hR : 0 < R)
    (hb : 0 < b) (hbR : b < R) (hp : 0 < p) (hpangle : p * (β - α) < Real.pi) {l : Filter ℂ}
    (hge : ∀ᶠ w in l, max 0 (Real.log R) ≤ w.re) (him : ∀ᶠ w in l, w.im ∈ Icc α β) (N : ℕ) :
    (fun w => ∑' j, logSectorTerm a α β b p (j + (N + ⌈p⌉₊)) w) =O[l]
      (fun w => Complex.exp (-(N : ℂ) * w)) := by
  set mm := ⌈p⌉₊
  have hρ : b / R < 1 := (div_lt_one hR).2 hbR
  have hc : 0 < Real.cos (p * (β - α) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by linarith⟩
  refine IsBigO.of_bound (2 * b ^ (N + mm) * (1 - b / R)⁻¹) ?_
  filter_upwards [hge, him] with w hx hw
  have hx0 : 0 ≤ w.re := (le_max_left _ _).trans hx
  have hbx : b * Real.exp (-w.re) ≤ b / R := by
    rw [div_eq_mul_inv, ← Real.exp_log hR, ← Real.exp_neg]
    gcongr
    exact (le_max_right _ _).trans hx
  have he : Real.exp (p * w.re) * Real.exp (-w.re) ^ (N + mm) ≤ Real.exp (-N * w.re) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    gcongr
    push_cast
    nlinarith [Nat.le_ceil p]
  refine (tsum_of_norm_bounded ((hasSum_geometric_of_lt_one (div_nonneg hb.le hR.le)
    hρ).mul_left (2 * b ^ (N + mm) * Real.exp (-N * w.re))) fun j => ?_).trans_eq ?_
  · calc ‖logSectorTerm a α β b p (j + (N + mm)) w‖
        ≤ 2 * Real.exp (p * w.re) * (b * Real.exp (-w.re)) ^ (j + (N + mm)) :=
          (norm_logSectorTerm_le a hb.le _
            (hc.le.trans (cos_half_width_le_cos hp hpangle hw))).1
      _ = 2 * b ^ (N + mm) * (Real.exp (p * w.re) * Real.exp (-w.re) ^ (N + mm)) *
            (b * Real.exp (-w.re)) ^ j := by
          rw [pow_add, mul_pow b _ (N + mm)]; ring
      _ ≤ 2 * b ^ (N + mm) * Real.exp (-N * w.re) * (b / R) ^ j := by
          gcongr
  · rw [norm_exp_neg_nat_mul]; ring

end PrescribedSeries

open PrescribedSeries

/-- The analytic cutoff construction converges normally on any bounded logarithmic sector and
has the prescribed expansion, even when the sector covers more than one full turn.
Olver, Chapter 1, §9. Zero coefficients are omitted. -/
theorem exists_analytic_cutoff_sum_log_sector (a : ℕ → ℂ) {α β R b p : ℝ}
    (hαβ : α < β) (hR : 0 < R) (hb : 0 < b) (hbR : b < R)
    (hp : 0 < p) (hpangle : p * (β - α) < Real.pi) :
    let term : ℕ → ℂ → ℂ := fun n w => if a n = 0 then 0 else
      a n * Complex.exp (-(n : ℂ) * w) *
        (1 - Complex.exp (-Complex.exp (p * (w - Complex.I * ((α + β) / 2))) *
          (b : ℂ) ^ n / ‖a n‖))
    SummableLocallyUniformlyOn term {w | Real.log R < w.re ∧ w.im ∈ Icc α β} ∧
      ∃ f : ℂ → ℂ,
        AnalyticOnNhd ℂ f {w | Real.log R < w.re ∧ w.im ∈ Icc α β} ∧
        (∀ w, Real.log R < w.re → w.im ∈ Icc α β → HasSum (fun n => term n w) (f w)) ∧
        HasAsymptoticExpansion (comap Complex.re atTop ⊓ 𝓟 {w | w.im ∈ Icc α β})
          (fun n w => Complex.exp (-(n : ℂ) * w)) a f := by
  intro term
  have hterm : term = logSectorTerm a α β b p := rfl
  rw [hterm]
  -- Widen the closed strip to an open strip on which the rotated cosine stays nonnegative.
  set θ := (α + β) / 2 with hθ
  set δ := (Real.pi / p - (β - α)) / 4 with hδ
  have hpδ : p * δ = (Real.pi - p * (β - α)) / 4 := by rw [hδ]; field_simp
  set U : Set ℂ := {w | Real.log R < w.re ∧ w.im ∈ Ioo (α - δ) (β + δ)}
  have hUopen : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_Ioo.preimage Complex.continuous_im)
  have hsU : {w : ℂ | Real.log R < w.re ∧ w.im ∈ Icc α β} ⊆ U := fun w hw =>
    ⟨hw.1, by nlinarith [hw.2.1], by nlinarith [hw.2.2]⟩
  have hsumU : SummableLocallyUniformlyOn (logSectorTerm a α β b p) U := by
    refine summableLocallyUniformlyOn_logSectorTerm a hR hb hbR hp.le hUopen (fun w hw => hw.1)
      fun w hw => ?_
    obtain ⟨-, h1, h2⟩ := hw
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> nlinarith
  refine ⟨hsumU.mono hsU, fun w => ∑' n, logSectorTerm a α β b p n w, ?_, ?_, ?_⟩
  · have hdiffT : ∀ n, Differentiable ℂ (logSectorTerm a α β b p n) := fun n => by
      unfold logSectorTerm
      split_ifs
      · exact differentiable_const 0
      · fun_prop
    have hdiff : DifferentiableOn ℂ (fun w => ∑' n, logSectorTerm a α β b p n w) U :=
      (hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.1
        hsumU.hasSumLocallyUniformlyOn).differentiableOn
        (Eventually.of_forall fun s => DifferentiableOn.fun_sum fun n _ =>
          (hdiffT n).differentiableOn) hUopen
    exact (hdiff.analyticOnNhd hUopen).mono hsU
  · exact fun w h1 h2 => hsumU.hasSumLocallyUniformlyOn.hasSum (hsU ⟨h1, h2⟩)
  -- Split the series at `N + ⌈p⌉` and bound the three pieces.
  intro N
  set l := comap Complex.re atTop ⊓ 𝓟 {w : ℂ | w.im ∈ Icc α β}
  set mm := ⌈p⌉₊
  set T := logSectorTerm a α β b p
  have hge : ∀ X : ℝ, ∀ᶠ w in l, X ≤ w.re := fun X =>
    mem_inf_of_left (tendsto_comap.eventually (eventually_ge_atTop X))
  have him : ∀ᶠ w in l, w.im ∈ Icc α β := mem_inf_of_right (mem_principal_self _)
  have hsplit : ∀ᶠ w in l, (∑' n, T n w) - ∑ n ∈ range N, Complex.exp (-(n : ℂ) * w) • a n =
      ∑ n ∈ range N, (T n w - a n * Complex.exp (-(n : ℂ) * w)) +
        ∑ k ∈ range mm, T (N + k) w + ∑' j, T (j + (N + mm)) w := by
    filter_upwards [hge (Real.log R + 1), him] with w hw hwi
    have hs : Summable fun n => T n w :=
      (hsumU.hasSumLocallyUniformlyOn.hasSum (hsU ⟨by linarith, hwi⟩)).summable
    rw [← hs.sum_add_tsum_nat_add (N + mm), Finset.sum_range_add, Finset.sum_sub_distrib]
    simp only [smul_eq_mul, mul_comm (Complex.exp _)]
    ring
  have hA : (fun w => ∑ n ∈ range N, (T n w - a n * Complex.exp (-(n : ℂ) * w))) =O[l]
      (fun w => Complex.exp (-(N : ℂ) * w)) := by
    convert IsBigO.sum (s := range N) (l := l) (g := fun w => Complex.exp (-(N : ℂ) * w))
      (A := fun n w => T n w - a n * Complex.exp (-(n : ℂ) * w)) fun n _ =>
        isBigO_logSectorTerm_sub a hαβ hb hp hpangle hge him n N using 1
    ext w
    simp only [Finset.sum_apply]
  have hB : (fun w => ∑ k ∈ range mm, T (N + k) w) =O[l]
      (fun w => Complex.exp (-(N : ℂ) * w)) := by
    convert IsBigO.sum (s := range mm) (l := l) (g := fun w => Complex.exp (-(N : ℂ) * w))
      (A := fun k w => T (N + k) w) fun k _ =>
        isBigO_logSectorTerm_add a hαβ hb hp hpangle (hge 0) him N k using 1
    ext w
    simp only [Finset.sum_apply]
  have hC := isBigO_tsum_logSectorTerm_tail a hαβ hR hb hbR hp hpangle (hge _) him N
  exact ((hA.add hB).add hC).congr' (hsplit.mono fun w hw => hw.symm) EventuallyEq.rfl

end Asymptotics
