/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.RingTheory.Binomial
import Mathlib.Analysis.PSeries
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# Inclusion theorems for Cesàro and Abel summation

Andrews, Askey and Roy, *Special Functions*, Appendix B, Theorems B.1.1–B.1.2
and §B.2. Ordered partial sums,
instead of unconditional `HasSum`, express convergence of the original series.
The statements use Mathlib sums and filters without a duplicate summability predicate.
-/

public section

open Filter Finset
open scoped Topology

namespace Complex

/-- Abel's tail bound: if the tails `r k` of a series have norm at most `ε` from `m` on,
then the partial power sums from `m` to `n` at a point of `[0, 1]` have norm at most `2ε`. -/
theorem norm_sum_Ico_mul_pow_le {a r : ℕ → ℂ} {ε x : ℝ} {m : ℕ}
    (hr : ∀ k, r k - r (k + 1) = a k) (hε : ∀ k, m ≤ k → ‖r k‖ ≤ ε)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) (hmn : m ≤ n) :
    ‖∑ i ∈ Ico m n, a i * (x : ℂ) ^ i‖ ≤ 2 * ε := by
  have key : ∀ n, m ≤ n →
      ‖∑ i ∈ Ico m n, a i * (x : ℂ) ^ i + r n * (x : ℂ) ^ n‖ ≤ ε * (2 * x ^ m - x ^ n) := by
    intro n hmn
    induction n, hmn using Nat.le_induction with
    | base =>
      simp only [Ico_self, sum_empty, zero_add, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hx0]
      nlinarith [hε m le_rfl, pow_nonneg hx0 m]
    | succ n hmn ih =>
      rw [sum_Ico_succ_top hmn, ← hr n]
      have hxn : x ^ (n + 1) ≤ x ^ n := pow_le_pow_of_le_one hx0 hx1 (Nat.le_succ n)
      have e : ∑ i ∈ Ico m n, a i * (x : ℂ) ^ i + (r n - r (n + 1)) * (x : ℂ) ^ n +
          r (n + 1) * (x : ℂ) ^ (n + 1) = (∑ i ∈ Ico m n, a i * (x : ℂ) ^ i + r n * (x : ℂ) ^ n)
            - r (n + 1) * (((x ^ n - x ^ (n + 1) : ℝ)) : ℂ) := by
        push_cast
        ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      nlinarith [hε (n + 1) (by omega), norm_nonneg (r (n + 1))]
  have h1 := key n hmn
  have h2 : ‖r n * (x : ℂ) ^ n‖ ≤ ε * x ^ n := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx0]
    exact mul_le_mul_of_nonneg_right (hε n hmn) (pow_nonneg hx0 n)
  have hxm : x ^ m ≤ 1 := pow_le_one₀ hx0 hx1
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε m le_rfl)
  calc _ = ‖(∑ i ∈ Ico m n, a i * (x : ℂ) ^ i + r n * (x : ℂ) ^ n) - r n * (x : ℂ) ^ n‖ := by
        rw [add_sub_cancel_right]
    _ ≤ ε * (2 * x ^ m - x ^ n) + ε * x ^ n := (norm_sub_le _ _).trans (add_le_add h1 h2)
    _ ≤ 2 * ε := by nlinarith

/-- Differencing the coefficients of a summable power series multiplies its sum by `1 - z`. -/
theorem hasSum_mul_pow_of_eq_sub {b c : ℕ → ℂ} {z : ℂ} (hc : Summable fun n => c n * z ^ n)
    (h0 : b 0 = c 0) (hs : ∀ n, b (n + 1) = c (n + 1) - c n) :
    HasSum (fun n => b n * z ^ n) ((1 - z) * ∑' n, c n * z ^ n) := by
  have h1 := hc.hasSum
  have h2 : HasSum (fun n => c (n + 1) * z ^ (n + 1))
      ((∑' n, c n * z ^ n) - ∑ i ∈ range 1, c i * z ^ i) :=
    (hasSum_nat_add_iff' 1).mpr h1
  have h3 := (h2.sub (h1.mul_left z))
  rw [← hasSum_nat_add_iff' 1]
  convert h3 using 1
  · funext n
    rw [hs, pow_succ]
    ring
  · simp [h0]
    ring

/-- The series `∑ (n + 1) x ^ n` sums to `(1 - x)⁻²` in a normed field. -/
theorem hasSum_succ_mul_geometric {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {x : 𝕜} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ => ((n : 𝕜) + 1) * x ^ n) (((1 - x) ^ 2)⁻¹) := by
  have hx1 : 1 - x ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    simp [← h] at hx
  convert (hasSum_coe_mul_geometric_of_norm_lt_one hx).add (hasSum_geometric_of_norm_lt_one hx)
    using 1
  · funext n
    ring
  · field_simp
    ring


/-- Cesàro convergence bounds the deviation of the second partial sums from linear growth. -/
theorem exists_norm_sum_sub_le {σ : ℕ → ℂ} {S : ℂ}
    (h : Tendsto (fun N : ℕ => σ N / (N + 1 : ℂ)) atTop (𝓝 S)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K, 0 ≤ K ∧ ∀ n : ℕ, ‖σ n - (n + 1) * S‖ ≤ (n + 1) * ε + K := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h) ε hε
  refine ⟨∑ n ∈ range N, ‖σ n - (n + 1) * S‖, sum_nonneg fun _ _ => norm_nonneg _,
    fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · have := single_le_sum (f := fun n => ‖σ n - (n + 1) * S‖) (fun _ _ => norm_nonneg _)
      (mem_range.mpr hn)
    have : (0 : ℝ) ≤ (n + 1) * ε := by positivity
    linarith
  · have hn1 : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have e : σ n - (n + 1) * S = (n + 1 : ℂ) * (σ n / (n + 1 : ℂ) - S) := by
      field_simp
    have hd := (hN n hn).le
    rw [dist_eq_norm] at hd
    rw [e, norm_mul,
      show ‖(n + 1 : ℂ)‖ = (n + 1 : ℝ) by exact_mod_cast Complex.norm_natCast (n + 1)]
    have := sum_nonneg (s := range N) fun i _ => norm_nonneg (σ i - (i + 1) * S)
    nlinarith

/-- The Abel mean of a Cesàro-summable series is within `ε + K (1 - x)` of its Cesàro sum. -/
theorem exists_abel_bound_of_tendsto_cesaro {a : ℕ → ℂ} {S : ℂ}
    (h : Tendsto (fun N : ℕ =>
      (∑ n ∈ range (N + 1), ∑ k ∈ range (n + 1), a k) / (N + 1 : ℂ)) atTop (𝓝 S))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K, 0 ≤ K ∧ ∀ x : ℝ, 0 ≤ x → x < 1 → Summable (fun n => a n * (x : ℂ) ^ n) ∧
      ‖∑' n, a n * (x : ℂ) ^ n - S‖ ≤ ε + K * (1 - x) := by
  set s : ℕ → ℂ := fun n => ∑ k ∈ range (n + 1), a k
  set σ : ℕ → ℂ := fun N => ∑ n ∈ range (N + 1), s n
  obtain ⟨K, hK0, hK⟩ := exists_norm_sum_sub_le (σ := σ) h hε
  refine ⟨K, hK0, fun x hx0 hx1 => ?_⟩
  set z : ℂ := (x : ℂ)
  have hz : ‖z‖ = x := by simp [z, Real.norm_of_nonneg hx0]
  have hz1 : ‖z‖ < 1 := hz ▸ hx1
  have hgR : HasSum (fun n : ℕ => ((n + 1) * ε + K) * x ^ n)
      (ε * ((1 - x) ^ 2)⁻¹ + K * (1 - x)⁻¹) := by
    have h1 := (hasSum_succ_mul_geometric (𝕜 := ℝ) (x := x) (by
      rwa [Real.norm_of_nonneg hx0])).mul_left ε
    have h2 := (hasSum_geometric_of_lt_one hx0 hx1).mul_left K
    convert h1.add h2 using 1
    funext n
    ring
  have hdb : ∀ n, ‖(σ n - (n + 1) * S) * z ^ n‖ ≤ ((n + 1) * ε + K) * x ^ n := fun n => by
    rw [norm_mul, norm_pow, hz]
    exact mul_le_mul_of_nonneg_right (hK n) (pow_nonneg hx0 n)
  have hd : Summable fun n => (σ n - (n + 1) * S) * z ^ n :=
    Summable.of_norm_bounded hgR.summable hdb
  have hG := hasSum_succ_mul_geometric hz1
  have hσ : HasSum (fun n => σ n * z ^ n)
      (∑' n, (σ n - (n + 1) * S) * z ^ n + S * ((1 - z) ^ 2)⁻¹) := by
    convert hd.hasSum.add (hG.mul_left S) using 1
    funext n
    ring
  have hs := hasSum_mul_pow_of_eq_sub (b := s) hσ.summable (by simp [s, σ])
    (fun n => by simp only [σ, sum_range_succ (n := n + 1)]; ring)
  have ha := hasSum_mul_pow_of_eq_sub (b := a) hs.summable (by simp [s])
    (fun n => by simp only [s, sum_range_succ (n := n + 1)]; ring)
  refine ⟨ha.summable, ?_⟩
  have hz1' : (1 - z) ≠ 0 := by
    intro h0
    rw [sub_eq_zero] at h0
    rw [← h0] at hz1
    simp at hz1
  rw [ha.tsum_eq, hs.tsum_eq, hσ.tsum_eq]
  have hb := tsum_of_norm_bounded hgR hdb
  set D := ∑' n, (σ n - (n + 1) * S) * z ^ n
  have e : (1 - z) * ((1 - z) * (D + S * ((1 - z) ^ 2)⁻¹)) - S = (1 - z) ^ 2 * D := by
    field_simp
    ring
  rw [e, norm_mul, norm_pow, show ‖1 - z‖ = 1 - x by
    rw [show (1 - z) = ((1 - x : ℝ) : ℂ) by simp [z], Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]]
  have hx1' : 0 < 1 - x := by linarith
  calc (1 - x) ^ 2 * ‖D‖
      ≤ (1 - x) ^ 2 * (ε * ((1 - x) ^ 2)⁻¹ + K * (1 - x)⁻¹) := by gcongr
    _ = ε + K * (1 - x) := by field_simp [hx1'.ne']

/-- Abel's theorem in its uniform closed-radius form. At the boundary one uses the
ordered series sum, which can differ from the unconditional totalized `tsum`.
Andrews–Askey–Roy, *Special Functions*, Theorem B.1.1, p. 599.
-/
theorem tendstoUniformlyOn_partial_powerSeries_of_tendsto_sum {a : ℕ → ℂ} {S : ℂ}
    (h : Tendsto (fun N => ∑ n ∈ range N, a n) atTop (𝓝 S)) :
    TendstoUniformlyOn (fun N (x : ℝ) => ∑ n ∈ range N, a n * (x : ℂ) ^ n)
      (fun x : ℝ => if x = 1 then S else ∑' n, a n * (x : ℂ) ^ n)
      atTop (Set.Icc (0 : ℝ) 1) := by
  set r : ℕ → ℂ := fun k => S - ∑ n ∈ range k, a n
  have hr : ∀ k, r k - r (k + 1) = a k := fun k => by simp [r, sum_range_succ]
  have hr0 : Tendsto r atTop (𝓝 0) := by
    simpa [r] using (tendsto_const_nhds (x := S)).sub h
  refine UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto ?_ ?_
  · rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hr0) (ε / 3) (by positivity)
    have hb : ∀ k, N ≤ k → ‖r k‖ ≤ ε / 3 := fun k hk => by
      simpa using (hN k hk).le
    have hmain : ∀ m n, N ≤ m → m ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
        dist (∑ i ∈ range m, a i * (x : ℂ) ^ i) (∑ i ∈ range n, a i * (x : ℂ) ^ i) < ε := by
      intro m n hNm hmn x hx
      rw [dist_comm, dist_eq_norm, ← sum_Ico_eq_sub _ hmn]
      have := norm_sum_Ico_mul_pow_le hr (fun k hk => hb k (hNm.trans hk)) hx.1 hx.2 n hmn
      linarith
    refine ⟨N, fun m hm n hn x hx => ?_⟩
    rcases le_total m n with hmn | hnm
    · exact hmain m n hm hmn x hx
    · rw [dist_comm]; exact hmain n m hn hnm x hx
  · intro x hx
    by_cases h1 : x = 1
    · simpa [h1] using h
    · simp only [h1, ↓reduceIte]
      have hlt : ‖(x : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hx.1]
        exact lt_of_le_of_ne hx.2 h1
      exact (summable_powerSeries_of_norm_lt_one h.cauchySeq hlt).hasSum.tendsto_sum_nat

/-- A series summable by the first Cesàro method has the same Abel sum.
Andrews–Askey–Roy, *Special Functions*, Theorem B.1.2, p. 600.
-/
theorem tendsto_tsum_powerSeries_of_tendsto_cesaro {a : ℕ → ℂ} {S : ℂ}
    (h : Tendsto (fun N : ℕ =>
      (∑ n ∈ range (N + 1), ∑ k ∈ range (n + 1), a k) / (N + 1 : ℂ)) atTop (𝓝 S)) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n => a n * (x : ℂ) ^ n)) ∧
      Tendsto (fun x : ℝ => ∑' n, a n * (x : ℂ) ^ n) (𝓝[<] 1) (𝓝 S) := by
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨K, -, hK⟩ := exists_abel_bound_of_tendsto_cesaro h one_pos
    exact (hK x hx.1.le hx.2).1
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨K, hK0, hK⟩ := exists_abel_bound_of_tendsto_cesaro h (half_pos hε)
    refine ⟨min 1 (ε / (2 * (K + 1))), by positivity, fun x hx hdx => ?_⟩
    have hx1 : x < 1 := hx
    rw [Real.dist_eq, abs_sub_lt_iff] at hdx
    have hδ1 := min_le_left 1 (ε / (2 * (K + 1)))
    have hδ2 := min_le_right 1 (ε / (2 * (K + 1)))
    have hb := (hK x (by linarith) hx1).2
    rw [dist_eq_norm]
    have h1x : 1 - x < ε / (2 * (K + 1)) := by linarith
    have hKx : K * (1 - x) ≤ (K + 1) * (1 - x) := by nlinarith
    have : (K + 1) * (1 - x) < ε / 2 := by
      rw [lt_div_iff₀ (by positivity)] at h1x
      nlinarith
    linarith

/-- Chu–Vandermonde convolution for normalized rising factorials. -/
theorem ascPochhammer_eval_div_factorial_add (x y : ℝ) (n : ℕ) :
    (ascPochhammer ℝ n).eval (x + y) / n.factorial =
      ∑ ij ∈ antidiagonal n, (ascPochhammer ℝ ij.1).eval x / ij.1.factorial *
        ((ascPochhammer ℝ ij.2).eval y / ij.2.factorial) := by
  have hmc (r : ℝ) (k : ℕ) : (ascPochhammer ℝ k).eval r / k.factorial =
      Ring.multichoose r k := by
    have := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r k
    rw [Polynomial.ascPochhammer_smeval_eq_eval, nsmul_eq_mul] at this
    rw [← this]
    field_simp
  have hneg (r : ℝ) (k : ℕ) : Ring.choose (-r) k = (-1) ^ k * Ring.multichoose r k := by
    rw [Ring.choose_neg', Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow_natCast]
    push_cast
    ring
  simp only [hmc]
  have := Ring.add_choose_eq (r := -x) (s := -y) n (Commute.all _ _)
  rw [← neg_add, hneg] at this
  simp only [hneg] at this
  have h1 : ((-1 : ℝ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  refine mul_left_cancel₀ h1 ?_
  rw [this, mul_sum]
  refine sum_congr rfl fun ij hij => ?_
  rw [← (mem_antidiagonal.1 hij), pow_add]
  ring

/-- One step of the normalized rising factorial `(x)_n / n!`. -/
theorem ascPochhammer_eval_div_factorial_succ (x : ℝ) (n : ℕ) :
    (ascPochhammer ℝ (n + 1)).eval x / (n + 1).factorial =
      (ascPochhammer ℝ n).eval x / n.factorial * ((x + n) / (n + 1)) := by
  rw [ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp

/-- The normalized rising factorial `(x)_n / n!` is positive for positive `x`. -/
theorem ascPochhammer_eval_div_factorial_pos {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval x / n.factorial :=
  div_pos (ascPochhammer_pos n x hx) (by positivity)

/-- For `0 < x < y` the ratio `(x)_m / (y)_m` tends to zero. -/
theorem tendsto_ascPochhammer_eval_div_eval {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    Tendsto (fun m : ℕ => (ascPochhammer ℝ m).eval x / (ascPochhammer ℝ m).eval y) atTop
      (𝓝 0) := by
  have hy : 0 < y := hx.trans hxy
  set K := max 1 y
  have hK : 0 < K := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hbound (m : ℕ) : (ascPochhammer ℝ m).eval x / (ascPochhammer ℝ m).eval y ≤
      Real.exp (-((y - x) / K) * ∑ i ∈ range m, 1 / ((i : ℝ) + 1)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, mul_div_mul_comm, sum_range_succ,
        mul_add, Real.exp_add]
      have hym : 0 < y + m := by positivity
      have hf : (x + m) / (y + m) ≤ Real.exp (-((y - x) / K) * (1 / ((m : ℝ) + 1))) := by
        have h1 : (x + m) / (y + m) = -((y - x) / (y + m)) + 1 := by field_simp; ring
        rw [h1]
        refine (Real.add_one_le_exp _).trans (Real.exp_le_exp.2 ?_)
        have h2 : y + m ≤ K * (m + 1) := by
          have := le_max_left 1 y; have := le_max_right 1 y
          nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
        rw [neg_mul, neg_le_neg_iff, div_mul_div_comm, mul_one]
        exact div_le_div_of_nonneg_left (by linarith) hym h2
      exact mul_le_mul ih hf (div_nonneg (by positivity) hym.le) (Real.exp_pos _).le
  have hlim : Tendsto (fun m : ℕ => Real.exp (-((y - x) / K) *
      ∑ i ∈ range m, 1 / ((i : ℝ) + 1))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos (div_pos (by linarith) hK))
      Real.tendsto_sum_range_one_div_nat_succ_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun m => (div_pos (ascPochhammer_pos m x hx) (ascPochhammer_pos m y hy)).le) hbound

/-- Shifting the normalized rising factorial `(y)_m / m!` by `j` steps changes it by at
most the factor `max 1 y⁻¹ ^ j`. -/
theorem ascPochhammer_eval_div_factorial_le_pow_mul {y : ℝ} (hy : 0 < y) (m j : ℕ) :
    (ascPochhammer ℝ m).eval y / m.factorial ≤
      max 1 y⁻¹ ^ j * ((ascPochhammer ℝ (m + j)).eval y / (m + j).factorial) := by
  induction j with
  | zero => simp
  | succ j ih =>
    refine ih.trans ?_
    rw [← add_assoc, ascPochhammer_eval_div_factorial_succ, pow_succ]
    have hP := ascPochhammer_eval_div_factorial_pos hy (m + j)
    set P := (ascPochhammer ℝ (m + j)).eval y / (m + j).factorial
    have hD : 1 ≤ max 1 y⁻¹ * ((y + ((m + j : ℕ) : ℝ)) / ((m + j : ℕ) + 1)) := by
      set n : ℝ := ((m + j : ℕ) : ℝ)
      have hn : 0 ≤ n := Nat.cast_nonneg _
      rw [mul_div_assoc', le_div_iff₀ (by linarith), one_mul]
      rcases le_total y 1 with h | h
      · have h1 : 1 ≤ y⁻¹ := one_le_inv₀ hy |>.2 h
        have h2 : y⁻¹ * (y + n) = 1 + y⁻¹ * n := by field_simp
        calc n + 1 ≤ 1 + y⁻¹ * n := by nlinarith
          _ = y⁻¹ * (y + n) := h2.symm
          _ ≤ max 1 y⁻¹ * (y + n) := by gcongr; exact le_max_right _ _
      · calc n + 1 ≤ 1 * (y + n) := by linarith
          _ ≤ max 1 y⁻¹ * (y + n) := by gcongr; exact le_max_left _ _
    have hpow : 0 ≤ max 1 y⁻¹ ^ j := pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
    calc max 1 y⁻¹ ^ j * P = max 1 y⁻¹ ^ j * P * 1 := (mul_one _).symm
      _ ≤ max 1 y⁻¹ ^ j * P * (max 1 y⁻¹ * ((y + ((m + j : ℕ) : ℝ)) / ((m + j : ℕ) + 1))) :=
        mul_le_mul_of_nonneg_left hD (mul_nonneg hpow hP.le)
      _ = _ := by push_cast; ring

/-- Toeplitz's regularity lemma: nonnegative weights with unit row sums whose columns tend
to zero preserve limits. -/
theorem tendsto_sum_mul_of_toeplitz {w : ℕ → ℕ → ℝ} {s : ℕ → ℂ} {S : ℂ}
    (hw0 : ∀ N j, 0 ≤ w N j) (hw1 : ∀ N, ∑ j ∈ range (N + 1), w N j = 1)
    (hwj : ∀ j, Tendsto (fun N => w N j) atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 S)) :
    Tendsto (fun N => ∑ j ∈ range (N + 1), (w N j : ℂ) * s j) atTop (𝓝 S) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.1 hs (ε / 2) (half_pos hε)
  set B := ∑ j ∈ range J, ‖s j - S‖ + 1
  have hB : 0 < B := by
    have := sum_nonneg fun j (_ : j ∈ range J) => norm_nonneg (s j - S)
    simp only [B]; linarith
  have hev : ∀ᶠ N in atTop, ∀ j ∈ range J, w N j < ε / 2 / B :=
    (eventually_all_finset _).2 fun j _ =>
      (hwj j).eventually (gt_mem_nhds (div_pos (half_pos hε) hB))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  refine ⟨max N₀ J, fun N hN => ?_⟩
  have hNJ : J ≤ N + 1 := by have := le_max_right N₀ J; omega
  have hN0 := hN₀ N (le_of_max_le_left hN)
  rw [dist_eq_norm]
  have hsum : ∑ j ∈ range (N + 1), (w N j : ℂ) * s j - S =
      ∑ j ∈ range (N + 1), (w N j : ℂ) * (s j - S) := by
    have : (∑ j ∈ range (N + 1), (w N j : ℂ)) = 1 := by exact_mod_cast hw1 N
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, this, one_mul]
  rw [hsum, ← sum_range_add_sum_Ico _ hNJ]
  have h1 : ‖∑ j ∈ range J, (w N j : ℂ) * (s j - S)‖ ≤ ε / 2 / B * (B - 1) := by
    refine (norm_sum_le _ _).trans ?_
    rw [show B - 1 = ∑ j ∈ range J, ‖s j - S‖ by simp [B], mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 N j)]
    exact mul_le_mul_of_nonneg_right (hN0 j hj).le (norm_nonneg _)
  have h2 : ‖∑ j ∈ Ico J (N + 1), (w N j : ℂ) * (s j - S)‖ ≤ ε / 2 := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Ico J (N + 1), ‖(w N j : ℂ) * (s j - S)‖
        ≤ ∑ j ∈ Ico J (N + 1), w N j * (ε / 2) := by
          refine sum_le_sum fun j hj => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 N j)]
          refine mul_le_mul_of_nonneg_left ?_ (hw0 N j)
          rw [← dist_eq_norm]
          exact (hJ j (mem_Ico.1 hj).1).le
      _ = (∑ j ∈ Ico J (N + 1), w N j) * (ε / 2) := by rw [sum_mul]
      _ ≤ 1 * (ε / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (half_pos hε).le
          rw [← hw1 N, ← sum_range_add_sum_Ico _ hNJ]
          exact le_add_of_nonneg_left (sum_nonneg fun j _ => hw0 N j)
      _ = ε / 2 := one_mul _
  have h3 : ε / 2 / B * (B - 1) < ε / 2 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hB]
    nlinarith
  calc _ ≤ _ := norm_add_le _ _
    _ < ε := by linarith

/-- The complex Cesàro normalization is the cast of the real one. -/
theorem cesaro_mean_eq_ofReal (a : ℕ → ℂ) (γ : ℝ) (N : ℕ) :
    (N.factorial : ℂ) / (ascPochhammer ℂ N).eval ((γ : ℂ) + 1) *
        ∑ k ∈ range (N + 1), (ascPochhammer ℂ (N - k)).eval ((γ : ℂ) + 1) /
          (N - k).factorial * a k =
      (∑ k ∈ range (N + 1), (((ascPochhammer ℝ (N - k)).eval (γ + 1) /
          (N - k).factorial : ℝ) : ℂ) * a k) /
        (((ascPochhammer ℝ N).eval (γ + 1) / N.factorial : ℝ) : ℂ) := by
  have hc (n : ℕ) : (ascPochhammer ℂ n).eval ((γ : ℂ) + 1) =
      (((ascPochhammer ℝ n).eval (γ + 1) : ℝ) : ℂ) := by
    rw [← ascPochhammer_map Complex.ofRealHom,
      show (γ : ℂ) + 1 = Complex.ofRealHom (γ + 1) by simp, Polynomial.eval_map_apply]
    rfl
  simp only [hc]
  push_cast
  rw [div_mul_eq_mul_div, div_div_eq_mul_div, mul_comm]

/-- Inclusion of generalized Cesàro methods: increasing a real order greater than `-1`
preserves every sum. Andrews–Askey–Roy, *Special Functions*, §B.2, pp. 602–603.
-/
theorem tendsto_cesaro_order_of_lt {a : ℕ → ℂ} {S : ℂ} {α β : ℝ}
    (hα : -1 < α) (hαβ : α < β)
    (h : Tendsto (fun N : ℕ =>
      (N.factorial : ℂ) / (ascPochhammer ℂ N).eval ((α : ℂ) + 1) *
        ∑ k ∈ range (N + 1),
          (ascPochhammer ℂ (N - k)).eval ((α : ℂ) + 1) /
            (N - k).factorial * a k) atTop (𝓝 S)) :
    Tendsto (fun N : ℕ =>
      (N.factorial : ℂ) / (ascPochhammer ℂ N).eval ((β : ℂ) + 1) *
        ∑ k ∈ range (N + 1),
          (ascPochhammer ℂ (N - k)).eval ((β : ℂ) + 1) /
            (N - k).factorial * a k) atTop (𝓝 S) := by
  obtain ⟨e, he⟩ : ∃ e : ℝ → ℕ → ℝ, ∀ γ n,
      e γ n = (ascPochhammer ℝ n).eval (γ + 1) / n.factorial := ⟨_, fun _ _ => rfl⟩
  simp only [cesaro_mean_eq_ofReal, ← he] at h ⊢
  set γ := β - α - 1
  have hpos (δ : ℝ) (hδ : -1 < δ) (n : ℕ) : 0 < e δ n := by
    rw [he]; exact ascPochhammer_eval_div_factorial_pos (by linarith) n
  have hαp := hpos α hα
  have hβp := hpos β (by linarith)
  have hγp := hpos γ (by simp only [γ]; linarith)
  have hvdm (n : ℕ) : e β n = ∑ k ∈ range (n + 1), e α k * e γ (n - k) := by
    rw [he, show β + 1 = (α + 1) + (γ + 1) by simp only [γ]; ring,
      ascPochhammer_eval_div_factorial_add, Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => (ascPochhammer ℝ i).eval (α + 1) / i.factorial *
          ((ascPochhammer ℝ j).eval (γ + 1) / j.factorial))]
    simp only [he]
  set A : ℕ → ℂ := fun N => ∑ k ∈ range (N + 1), (e α (N - k) : ℂ) * a k
  have hconv (N : ℕ) : ∑ k ∈ range (N + 1), (e β (N - k) : ℂ) * a k =
      ∑ j ∈ range (N + 1), (e γ (N - j) : ℂ) * A j := by
    have key : PowerSeries.mk (fun n => (e β n : ℂ)) =
        PowerSeries.mk (fun n => (e α n : ℂ)) * PowerSeries.mk (fun n => (e γ n : ℂ)) := by
      ext n
      simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, hvdm]
      push_cast
      rfl
    have := congrArg (PowerSeries.coeff N) (congrArg (PowerSeries.mk a * ·) key)
    simp only [← mul_assoc, PowerSeries.coeff_mul, PowerSeries.coeff_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at this
    simp only [A]
    rw [show ∑ k ∈ range (N + 1), (e β (N - k) : ℂ) * a k =
      ∑ k ∈ range (N + 1), a k * (e β (N - k) : ℂ) from sum_congr rfl fun _ _ => mul_comm _ _]
    rw [this]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_comm]
    congr 1
    exact sum_congr rfl fun _ _ => mul_comm _ _
  set w : ℕ → ℕ → ℝ := fun N j => e γ (N - j) * e α j / e β N
  have hmean (N : ℕ) : (∑ k ∈ range (N + 1), (e β (N - k) : ℂ) * a k) / (e β N : ℂ) =
      ∑ j ∈ range (N + 1), (w N j : ℂ) * (A j / (e α j : ℂ)) := by
    rw [hconv, sum_div]
    refine sum_congr rfl fun j _ => ?_
    have h1 : (e α j : ℂ) ≠ 0 := ofReal_ne_zero.2 (hαp j).ne'
    have h2 : (e β N : ℂ) ≠ 0 := ofReal_ne_zero.2 (hβp N).ne'
    simp only [w]
    push_cast
    field_simp
  simp only [hmean]
  refine tendsto_sum_mul_of_toeplitz (fun N j => ?_) (fun N => ?_) (fun j => ?_) h
  · exact div_nonneg (mul_nonneg (hγp _).le (hαp _).le) (hβp _).le
  · simp only [w, ← sum_div]
    rw [div_eq_one_iff_eq (hβp N).ne', hvdm]
    exact sum_congr rfl fun k _ => mul_comm _ _
  · set D := max 1 (β + 1)⁻¹
    have hr := (tendsto_ascPochhammer_eval_div_eval (x := γ + 1) (y := β + 1)
      (by simp only [γ]; linarith) (by simp only [γ]; linarith)).comp (tendsto_sub_atTop_nat j)
    have hr' := hr.const_mul (e α j * D ^ j)
    rw [mul_zero] at hr'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr'
      (Eventually.of_forall fun N => ?_) ((eventually_ge_atTop j).mono fun N hN => ?_)
    · exact div_nonneg (mul_nonneg (hγp _).le (hαp _).le) (hβp _).le
    · have hb := ascPochhammer_eval_div_factorial_le_pow_mul (y := β + 1) (by linarith) (N - j) j
      rw [Nat.sub_add_cancel hN, ← he, ← he] at hb
      have hD : 0 < D ^ j := pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
      have hm := hβp (N - j)
      have hq : (ascPochhammer ℝ (N - j)).eval (γ + 1) /
          (ascPochhammer ℝ (N - j)).eval (β + 1) = e γ (N - j) / e β (N - j) := by
        rw [he, he, div_div_div_cancel_right₀ (by positivity)]
      simp only [Function.comp_apply, w, hq]
      rw [div_le_iff₀ (hβp N)]
      calc e γ (N - j) * e α j = e α j * D ^ j * (e γ (N - j) / e β (N - j)) *
            (e β (N - j) / D ^ j) := by field_simp
        _ ≤ e α j * D ^ j * (e γ (N - j) / e β (N - j)) * e β N := by
          gcongr
          · exact mul_nonneg (mul_nonneg (hαp j).le hD.le) (div_nonneg (hγp _).le hm.le)
          · rw [div_le_iff₀ hD]; linarith

end Complex
