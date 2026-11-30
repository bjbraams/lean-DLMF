/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
import DLMFMathlib.Analysis.Analytic.ScalarSeries
import DLMFMathlib.Analysis.Complex.TrigSeriesExtension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Resonant coefficient recursions with a logarithmic source

`ODE.ResonantCoefficients.coefficient` fixes the resonant coefficient to zero, and
`logCoefficient` cancels its finite obstruction. The formal recursion is defined over
any field; its coefficient equation assumes characteristic zero.

Summable convolution kernels and an eventually positive quadratic indicial bound
provide geometric majorants, including an inhomogeneous forcing term. For complex
analytic input series, the normalized coefficients retain the full convergence disc
and solve the inhomogeneous Frobenius equation there, including its center.
`HasFPowerSeriesOnBall.hasSum_frobenius_residual` and
`frobenius_coefficient_recurrence_of_equation` give both directions of the
coefficient-equation correspondence.

The proofs use Mathlib's scalar power-series multiplication and differentiation.
The forced convolution estimates extend the majorant arguments in
`DLMFMathlib.Analysis.ODE.FrobeniusMajorants`.
-/

public noncomputable section

open scoped BigOperators ENNReal
namespace ODE.ResonantCoefficients

variable {K : Type*} [Field K]

/-- Formal second-root coefficients with the resonant coefficient set to zero. -/
@[expose]
def coefficient (p q S : ℕ → K) (α : K) (N : ℕ) (c : K) : ℕ → K
  | 0 => if N = 0 then 0 else 1
  | n + 1 => if n + 1 = N then 0 else
      (-(∑ r : Fin (n + 1), coefficient p q S α N c r *
        ((α + (r : ℕ)) * p (n + 1 - r) + q (n + 1 - r))) -
          c * (if N ≤ n + 1 then S (n + 1 - N) else 0)) /
        (((n + 1 : ℕ) : K) * (((n + 1 : ℕ) : K) - N))
  decreasing_by exact r.isLt

/-- The zeroth coefficient distinguishes the repeated-root and distinct-root cases. -/
theorem coefficient_zero (p q S : ℕ → K) (α : K) (N : ℕ) (c : K) :
    coefficient p q S α N c 0 = if N = 0 then 0 else 1 := by rw [coefficient]

/-- The defining recursion at a positive index, with the resonant term set to zero. -/
theorem coefficient_succ (p q S : ℕ → K) (α : K) (N : ℕ) (c : K) (n : ℕ) :
    coefficient p q S α N c (n + 1) = if n + 1 = N then 0 else
      (-(∑ r : Fin (n + 1), coefficient p q S α N c r *
        ((α + (r : ℕ)) * p (n + 1 - r) + q (n + 1 - r))) -
          c * (if N ≤ n + 1 then S (n + 1 - N) else 0)) /
        (((n + 1 : ℕ) : K) * (((n + 1 : ℕ) : K) - N)) := by
  rw [coefficient]

/-- The coefficient at the resonant index vanishes by normalization. -/
theorem coefficient_resonant (p q S : ℕ → K) (α c : K) (N : ℕ) :
    coefficient p q S α N c N = 0 := by
  cases N <;> simp [coefficient]

/-- All coefficients before resonance are independent of the logarithmic multiplier. -/
theorem coefficient_eq_coefficient_zero_of_lt (p q S : ℕ → K) (α c : K) (N : ℕ) :
    ∀ n : ℕ, n < N → coefficient p q S α N c n = coefficient p q S α N 0 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    cases n with
    | zero => simp only [coefficient]
    | succ n =>
      have hs : (∑ r : Fin (n + 1), coefficient p q S α N c r *
          ((α + (r : ℕ)) * p (n + 1 - r) + q (n + 1 - r))) =
          ∑ r : Fin (n + 1), coefficient p q S α N 0 r *
            ((α + (r : ℕ)) * p (n + 1 - r) + q (n + 1 - r)) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [ih r r.isLt (r.isLt.trans hn)]
      simp only [coefficient, ite_eq_right hn.ne, ite_eq_right (not_le_of_gt hn),
        mul_zero, sub_zero, hs]

/-- The finite obstruction at the resonant index. -/
@[expose]
def obstruction (p q S : ℕ → K) (α : K) (N : ℕ) : K :=
  ∑ j ∈ Finset.range N,
    coefficient p q S α N 0 j * ((α + j) * p (N - j) + q (N - j))

/-- The defining finite coefficient obstruction. -/
theorem obstruction_def (p q S : ℕ → K) (α : K) (N : ℕ) :
    obstruction p q S α N = ∑ j ∈ Finset.range N,
      coefficient p q S α N 0 j * ((α + j) * p (N - j) + q (N - j)) := rfl

/-- The logarithmic multiplier cancels the resonant obstruction; a repeated root has
multiplier one. -/
@[expose]
def logCoefficient (p q S : ℕ → K) (α : K) (N : ℕ) : K :=
  if N = 0 then 1 else -obstruction p q S α N / (N : K)

/-- The defining logarithmic multiplier. -/
theorem logCoefficient_def (p q S : ℕ → K) (α : K) (N : ℕ) :
    logCoefficient p q S α N = if N = 0 then 1 else -obstruction p q S α N / (N : K) := rfl

/-- The logarithmic recursion satisfies the equation at every index, including
zero and the resonant index. -/
theorem coefficient_recurrence [CharZero K] (p q S : ℕ → K) (α : K) (N : ℕ)
    (hS : S 0 = (N : K)) :
    ∀ n : ℕ, (n : K) * ((n : K) - N) *
        coefficient p q S α N (logCoefficient p q S α N) n =
      -(∑ j ∈ Finset.range n, coefficient p q S α N (logCoefficient p q S α N) j *
        ((α + j) * p (n - j) + q (n - j))) -
          logCoefficient p q S α N * (if N ≤ n then S (n - N) else 0) := by
  intro n
  rcases n.eq_zero_or_pos with rfl | hn
  · have hforce : (if N ≤ 0 then S (0 - N) else 0) = 0 := by
      by_cases hN : N = 0
      · subst N
        simpa only [Nat.le_refl, ite_true, Nat.sub_self, Nat.cast_zero] using hS
      · rw [ite_eq_right (by omega : ¬ N ≤ 0)]
    simp only [Nat.cast_zero, zero_mul, Finset.range_zero, Finset.sum_empty, hforce,
      mul_zero, neg_zero, sub_zero]
  · by_cases hnN : n = N
    · subst n
      have hN : N ≠ 0 := by omega
      have hNK : (N : K) ≠ 0 := by exact_mod_cast hN
      have hs : (∑ j ∈ Finset.range N,
          coefficient p q S α N (logCoefficient p q S α N) j *
            ((α + j) * p (N - j) + q (N - j))) = obstruction p q S α N := by
        dsimp only [obstruction]
        apply Finset.sum_congr rfl
        intro j hj
        rw [coefficient_eq_coefficient_zero_of_lt p q S α _ N j (Finset.mem_range.mp hj)]
      simp only [sub_self, mul_zero, zero_mul, hs, Nat.le_refl, ite_true, Nat.sub_self, hS]
      dsimp only [logCoefficient]
      rw [ite_eq_right hN]
      field_simp [hNK]
      ring
    · rcases n with _ | n
      · omega
      have hden : ((n + 1 : ℕ) : K) * (((n + 1 : ℕ) : K) - N) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast (Nat.succ_ne_zero n))
          (sub_ne_zero.mpr (by exact_mod_cast hnN))
      rw [coefficient, ite_eq_right hnN, mul_div_cancel₀ _ hden]
      have hs : (∑ r : Fin (n + 1), coefficient p q S α N (logCoefficient p q S α N) r *
          ((α + (r : ℕ)) * p (n + 1 - r) + q (n + 1 - r))) =
          ∑ j ∈ Finset.range (n + 1), coefficient p q S α N (logCoefficient p q S α N) j *
            ((α + j) * p (n + 1 - j) + q (n + 1 - j)) := by
        rw [← Fin.sum_univ_eq_sum_range]
      rw [hs]

end ODE.ResonantCoefficients

namespace ODE.ResonantCoefficients

/-- Coefficients of the analytic source produced by multiplying a Frobenius solution by
its logarithm. -/
@[expose]
def sourceCoefficient {K : Type*} [Field K] (p a : ℕ → K) (α : K) (n : ℕ) : K :=
  (2 * (α + n) - 1) * a n + ∑ j ∈ Finset.range (n + 1), a j * p (n - j)

/-- The defining coefficient convolution for the logarithmic derivative source. -/
theorem sourceCoefficient_def {K : Type*} [Field K] (p a : ℕ → K) (α : K) (n : ℕ) :
    sourceCoefficient p a α n =
      (2 * (α + n) - 1) * a n + ∑ j ∈ Finset.range (n + 1), a j * p (n - j) := rfl

/-- The source coefficient at zero records the difference of the indicial roots. -/
theorem sourceCoefficient_zero {K : Type*} [Field K] (p a : ℕ → K) (α : K) (N : ℕ)
    (ha : a 0 = 1) (hroot : 2 * α + p 0 - 1 = N) : sourceCoefficient p a α 0 = N := by
  simp only [sourceCoefficient, Nat.cast_zero, add_zero, Nat.zero_add, Finset.sum_range_one,
    Nat.sub_zero, ha, mul_one, one_mul]
  linear_combination hroot

/-- The logarithmic source is represented by its coefficient series on the whole
convergence disc of its factors. -/
theorem hasSum_sourceCoefficient {p a : ℕ → ℂ} {Y : ℂ → ℂ}
    {r : ℝ≥0∞} {α z P : ℂ}
    (hY : HasFPowerSeriesOnBall Y (FormalMultilinearSeries.ofScalars ℂ a) 0 r)
    (hz : z ∈ Metric.eball (0 : ℂ) r)
    (hp : HasSum (fun n => p n * z ^ n) P) :
    HasSum (fun n => sourceCoefficient p a α n * z ^ n)
      (2 * z * deriv Y z + (2 * α + P - 1) * Y z) := by
  have h0 := hY.hasSum_mul_pow hz
  have h1 := hY.hasSum_z_mul_deriv hz
  have hpoly : HasSum (fun n : ℕ => (2 * (α + n) - 1) * a n * z ^ n)
      (2 * (z * deriv Y z) + (2 * α - 1) * Y z) := by
    convert (h1.mul_left 2).add (h0.mul_left (2 * α - 1)) using 1
    funext n
    ring
  have hprod := hasSum_sum_range_mul_of_summable_norm h0.summable.norm hp.summable.norm
  rw [h0.tsum_eq, hp.tsum_eq] at hprod
  have hc : HasSum (fun n => (∑ j ∈ Finset.range (n + 1), a j * p (n - j)) * z ^ n)
      (Y z * P) := by
    convert hprod using 1
    funext n
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    have hpow : z ^ j * z ^ (n - j) = z ^ n := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    calc
      (a j * p (n - j)) * z ^ n = (a j * p (n - j)) * (z ^ j * z ^ (n - j)) := by rw [hpow]
      _ = _ := by ring
  convert hpoly.add hc using 1
  · funext n
    dsimp only [sourceCoefficient]
    ring
  · ring

end ODE.ResonantCoefficients

/-- Multiplication by a natural power shifts a scalar power series by that index. -/
theorem HasSum.mul_pow_shift_nat {K : Type*} [CommRing K] [TopologicalSpace K]
    [IsTopologicalRing K] {a : ℕ → K} {z v : K}
    (h : HasSum (fun n => a n * z ^ n) v) (N : ℕ) :
    HasSum (fun n => (if N ≤ n then a (n - N) else 0) * z ^ n) (z ^ N * v) := by
  have hp : (∑ n ∈ Finset.range N, (if N ≤ n then a (n - N) else 0) * z ^ n) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    rw [ite_eq_right (not_le_of_gt (Finset.mem_range.mp hn)), zero_mul]
  rw [← hasSum_nat_add_iff' N, hp, sub_zero]
  convert h.mul_left (z ^ N) using 1
  funext n
  simp only [Nat.le_add_left, ite_true, Nat.add_sub_cancel_right, pow_add]
  ring


/-- A quadratic recurrence with a summable linear convolution kernel and a bounded
forcing term gives a bounded sequence, even if the recurrence starts only eventually. -/
theorem Real.exists_pos_bound_of_eventually_summable_convolution_recurrence
    {f w : ℕ → ℝ} {c M : ℝ} {n₀ : ℕ} (hc : 0 < c) (hw : ∀ n, 0 ≤ w n)
    (hsum : Summable w)
    (hf : ∀ n : ℕ, n₀ ≤ n → c * (n : ℝ) ^ 2 * f n ≤
      (∑ j ∈ Finset.range n, (j + 1 : ℝ) * w (n - j) * f j) + M) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, f n ≤ C := by
  let L := ∑' n, w n
  obtain ⟨N, hN⟩ := exists_nat_ge (max (n₀ : ℝ) (max 1 (2 * L / c)))
  have hN₀ : n₀ ≤ N := by exact_mod_cast (le_max_left (n₀ : ℝ) _).trans hN
  have hNpos : 1 ≤ N := by
    exact_mod_cast (le_max_left 1 (2 * L / c)).trans ((le_max_right (n₀ : ℝ) _).trans hN)
  have hLN : L ≤ c * N / 2 := by
    have ht := (le_max_right 1 (2 * L / c)).trans ((le_max_right (n₀ : ℝ) _).trans hN)
    have hm := (div_le_iff₀ hc).mp ht
    linarith
  have hbdd : BddAbove (f '' (Finset.range N : Set ℕ)) :=
    ((Finset.range N).finite_toSet.image f).bddAbove
  obtain ⟨B, hB⟩ := hbdd
  let C := max 1 (max B (2 * M / c))
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hBC : B ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hMC : M ≤ c * C / 2 := by
    have ht : 2 * M / c ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    have hm := (div_le_iff₀ hc).mp ht
    linarith
  refine ⟨C, hC, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hnN : n < N
    · exact (hB (Set.mem_image_of_mem f (Finset.mem_range.mpr hnN))).trans hBC
    have hNn : N ≤ n := Nat.le_of_not_gt hnN
    have hn : 1 ≤ n := hNpos.trans hNn
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnpos : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hnR
    have hLn : L ≤ c * n / 2 := hLN.trans (by gcongr)
    have hkernel : ∑ j ∈ Finset.range n, w (n - j) ≤ L := by
      have hi : Set.InjOn (fun j : ℕ => n - j) (Finset.range n : Set ℕ) := by
        intro i hi j hj hij
        simp only [Finset.mem_coe, Finset.mem_range] at hi hj
        dsimp only at hij
        omega
      rw [← Finset.sum_image hi]
      exact hsum.sum_le_tsum _ (fun k _ => hw k)
    have hsum_bound : (∑ j ∈ Finset.range n, (j + 1 : ℝ) * w (n - j) * f j) ≤
        c * (n : ℝ) ^ 2 * C / 2 := by
      calc
        _ ≤ ∑ j ∈ Finset.range n, (n : ℝ) * C * w (n - j) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjn := Finset.mem_range.mp hj
          have hjR : (j + 1 : ℝ) ≤ n := by exact_mod_cast (show j + 1 ≤ n from hjn)
          calc
            (j + 1 : ℝ) * w (n - j) * f j ≤ (j + 1 : ℝ) * w (n - j) * C :=
              mul_le_mul_of_nonneg_left (ih j hjn) (mul_nonneg (by positivity) (hw (n - j)))
            _ ≤ (n : ℝ) * C * w (n - j) := by
              nlinarith [mul_le_mul_of_nonneg_right hjR (mul_nonneg hC.le (hw (n - j)))]
        _ = (n : ℝ) * C * (∑ j ∈ Finset.range n, w (n - j)) := by rw [Finset.mul_sum]
        _ ≤ (n : ℝ) * C * L :=
          mul_le_mul_of_nonneg_left hkernel (mul_nonneg hnpos.le hC.le)
        _ ≤ c * (n : ℝ) ^ 2 * C / 2 := by
          nlinarith [mul_le_mul_of_nonneg_left hLn (mul_nonneg hnpos.le hC.le)]
    have hforcing : M ≤ c * (n : ℝ) ^ 2 * C / 2 := by
      have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have ht := mul_le_mul_of_nonneg_left hn2 (show 0 ≤ c * C / 2 by positivity)
      nlinarith
    apply (mul_le_mul_iff_right₀ (mul_pos hc (sq_pos_of_pos hnpos))).mp
    have ht := hf n (hN₀.trans hNn)
    linarith

/-- Summable weighted coefficient kernels give a geometric coefficient bound for a
Frobenius convolution recurrence with a positive quadratic indicial lower bound. -/
theorem ODE.exists_pos_norm_le_div_pow_of_eventually_convolution_recurrence
    {𝕜 : Type*} [NormedField 𝕜] {p q a d b : ℕ → 𝕜} {α : 𝕜} {r c M : ℝ} {n₀ : ℕ}
    (hr : 0 < r) (hc : 0 < c)
    (hp : Summable (fun n => ‖p n‖ * r ^ n))
    (hq : Summable (fun n => ‖α * p n + q n‖ * r ^ n))
    (hd : ∀ n : ℕ, n₀ ≤ n → c * (n : ℝ) ^ 2 ≤ ‖d n‖)
    (hb : ∀ n : ℕ, n₀ ≤ n → ‖b n‖ * r ^ n ≤ M)
    (hrec : ∀ n : ℕ, n₀ ≤ n → d n * a n =
      b n - ∑ j ∈ Finset.range n, a j * ((α + j) * p (n - j) + q (n - j))) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, ‖a n‖ ≤ C / r ^ n := by
  let w := fun n => (‖p n‖ + ‖α * p n + q n‖) * r ^ n
  have hw : ∀ n, 0 ≤ w n := fun n => by dsimp only [w]; positivity
  have hsum : Summable w := by
    simpa only [w, add_mul] using hp.add hq
  have hboundrec : ∀ n : ℕ, n₀ ≤ n → c * (n : ℝ) ^ 2 * (‖a n‖ * r ^ n) ≤
      (∑ j ∈ Finset.range n, (j + 1 : ℝ) * w (n - j) * (‖a j‖ * r ^ j)) + M := by
    intro n hn
    have hkernel (j k : ℕ) :
        ‖(α + j) * p k + q k‖ ≤ (j + 1 : ℝ) * (‖p k‖ + ‖α * p k + q k‖) := by
      have hnat : ‖(j : 𝕜)‖ ≤ (j : ℝ) := by
        have hb : ‖j • (1 : 𝕜)‖ ≤ (j : ℝ) * ‖(1 : 𝕜)‖ := norm_nsmul_le
        simpa only [nsmul_one, norm_one, mul_one] using hb
      calc
        ‖(α + j) * p k + q k‖ = ‖(α * p k + q k) + (j : 𝕜) * p k‖ := by
          congr 1
          ring
        _ ≤ ‖α * p k + q k‖ + ‖(j : 𝕜)‖ * ‖p k‖ := by
          simpa only [norm_mul] using norm_add_le (α * p k + q k) ((j : 𝕜) * p k)
        _ ≤ ‖α * p k + q k‖ + (j : ℝ) * ‖p k‖ := by
          gcongr
        _ ≤ (j + 1 : ℝ) * (‖p k‖ + ‖α * p k + q k‖) := by
          nlinarith [norm_nonneg (p k),
            mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (norm_nonneg (α * p k + q k))]
    have he := congrArg norm (hrec n hn)
    rw [norm_mul] at he
    have hmain : c * (n : ℝ) ^ 2 * (‖a n‖ * r ^ n) ≤
        ‖b n‖ * r ^ n + ‖∑ j ∈ Finset.range n,
          a j * ((α + j) * p (n - j) + q (n - j))‖ * r ^ n := by
      calc
        c * (n : ℝ) ^ 2 * (‖a n‖ * r ^ n) =
            (c * (n : ℝ) ^ 2 * ‖a n‖) * r ^ n := by ring
        _ ≤ (‖d n‖ * ‖a n‖) * r ^ n := by gcongr; exact hd n hn
        _ = ‖b n - ∑ j ∈ Finset.range n,
            a j * ((α + j) * p (n - j) + q (n - j))‖ * r ^ n := by rw [he]
        _ ≤ (‖b n‖ + ‖∑ j ∈ Finset.range n,
            a j * ((α + j) * p (n - j) + q (n - j))‖) * r ^ n := by
          gcongr
          exact norm_sub_le _ _
        _ = _ := by ring
    have hsumBound : ‖∑ j ∈ Finset.range n,
        a j * ((α + j) * p (n - j) + q (n - j))‖ * r ^ n ≤
        ∑ j ∈ Finset.range n, (j + 1 : ℝ) * w (n - j) * (‖a j‖ * r ^ j) := by
      calc
        _ ≤ (∑ j ∈ Finset.range n,
          ‖a j‖ * ‖(α + j) * p (n - j) + q (n - j)‖) * r ^ n := by
          gcongr
          simpa only [norm_mul] using norm_sum_le
            (Finset.range n) (fun j => a j * ((α + j) * p (n - j) + q (n - j)))
        _ ≤ (∑ j ∈ Finset.range n,
            ‖a j‖ * ((j + 1 : ℝ) * (‖p (n - j)‖ + ‖α * p (n - j) + q (n - j)‖))) * r ^ n := by
          gcongr with j
          exact hkernel j (n - j)
        _ = ∑ j ∈ Finset.range n, (j + 1 : ℝ) * w (n - j) * (‖a j‖ * r ^ j) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j hj
          have hrad : r ^ (n - j) * r ^ j = r ^ n := by
            rw [← pow_add, Nat.sub_add_cancel (Finset.mem_range.mp hj).le]
          dsimp only [w]
          rw [← hrad]
          ring
    exact hmain.trans (by linarith [hb n hn])
  obtain ⟨C, hC, hbound⟩ := Real.exists_pos_bound_of_eventually_summable_convolution_recurrence
    hc hw hsum hboundrec
  exact ⟨C, hC, fun n => (le_div_iff₀ (pow_pos hr n)).2 (hbound n)⟩


namespace ODE.ResonantCoefficients

open Complex

/-- The normalized resonant coefficient construction has the full convergence radius
of the input coefficient series and analytic logarithmic source. -/
theorem summable_norm_coefficient_mul_pow {p q a : ℕ → ℂ} {Y : ℂ → ℂ}
    {α β : ℂ} {N : ℕ} {R : ℝ}
    (hp : ∀ z : ℂ, ‖z‖ < R → Summable (fun n => p n * z ^ n))
    (hq : ∀ z : ℂ, ‖z‖ < R → Summable (fun n => q n * z ^ n))
    (hY : HasFPowerSeriesOnBall Y (FormalMultilinearSeries.ofScalars ℂ a) 0 (ENNReal.ofReal R))
    (ha : a 0 = 1) (hroot : 2 * α + p 0 - 1 = N) :
    let S := sourceCoefficient p a α
    let c := logCoefficient p q S β N
    ∀ r : ℝ, 0 ≤ r → r < R →
      Summable (fun n => ‖coefficient p q S β N c n‖ * r ^ n) := by
  intro S c r hr hrR
  obtain ⟨s, hrs, hsR⟩ := exists_between hrR
  have hs : 0 < s := lt_of_le_of_lt hr hrs
  have hsNorm : ‖(s : ℂ)‖ < R := by
    simpa only [norm_real, Real.norm_eq_abs, abs_of_pos hs] using hsR
  have hP : Summable (fun n => ‖p n‖ * s ^ n) := by
    simpa only [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hs] using
      (hp (s : ℂ) hsNorm).norm
  have hQseries : Summable (fun n => (β * p n + q n) * (s : ℂ) ^ n) := by
    convert ((hp (s : ℂ) hsNorm).mul_left β).add (hq (s : ℂ) hsNorm) using 1
    funext n
    ring
  have hQ : Summable (fun n => ‖β * p n + q n‖ * s ^ n) := by
    simpa only [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hs] using
      hQseries.norm
  have hball : (s : ℂ) ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal R) := by
    simpa only [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm,
      ENNReal.coe_lt_ofReal, coe_nnNorm] using hsNorm
  have hS := hasSum_sourceCoefficient (α := α) hY hball (hp (s : ℂ) hsNorm).hasSum
  have hshift := (hS.mul_pow_shift_nat N).mul_left (-c)
  let f := fun n => -c * (if N ≤ n then S (n - N) else 0)
  let b := coefficient p q S β N c
  have hforceSeries : Summable (fun n => f n * (s : ℂ) ^ n) := by
    simpa only [f, mul_assoc] using hshift.summable
  have hforceNorm : Summable (fun n => ‖f n‖ * s ^ n) := by
    simpa only [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hs] using
      hforceSeries.norm
  let M := ∑' n, ‖f n‖ * s ^ n
  have hforceBound (n : ℕ) : ‖f n‖ * s ^ n ≤ M := by
    simpa only [Finset.sum_singleton] using hforceNorm.sum_le_tsum {n}
      (fun k _ => mul_nonneg (norm_nonneg (f k)) (pow_nonneg hs.le k))
  have hden (n : ℕ) (hn : 2 * N + 1 ≤ n) :
      (1 / 2 : ℝ) * (n : ℝ) ^ 2 ≤ ‖(n : ℂ) * ((n : ℂ) - N)‖ := by
    have hnR : 2 * (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
    have hnorm : (n : ℝ) - N ≤ ‖(n : ℂ) - N‖ := by
      simpa only [sub_re, natCast_re] using re_le_norm ((n : ℂ) - N)
    have hv : (n : ℝ) / 2 ≤ ‖(n : ℂ) - N‖ := by linarith
    rw [norm_mul, norm_natCast]
    nlinarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) n)]
  have hS₀ : S 0 = (N : ℂ) := sourceCoefficient_zero p a α N ha hroot
  have hrec (n : ℕ) : (n : ℂ) * ((n : ℂ) - N) * b n =
      f n - ∑ j ∈ Finset.range n, b j * ((β + j) * p (n - j) + q (n - j)) := by
    have ht := coefficient_recurrence p q S β N hS₀ n
    dsimp only [b, c, f]
    linear_combination ht
  obtain ⟨C, _, hbound⟩ := ODE.exists_pos_norm_le_div_pow_of_eventually_convolution_recurrence
    (a := b) (d := fun n => (n : ℂ) * ((n : ℂ) - N)) (b := f) (n₀ := 2 * N + 1)
    hs (by norm_num : 0 < (1 / 2 : ℝ)) hP hQ hden (fun n _ => hforceBound n)
      (fun n _ => hrec n)
  have hratio : r / s < 1 := (div_lt_one hs).mpr hrs
  have hgeo := (summable_geometric_of_lt_one (div_nonneg hr hs.le) hratio).mul_left C
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hr n)) (fun n => ?_) hgeo
  calc
    ‖b n‖ * r ^ n ≤ (C / s ^ n) * r ^ n :=
      mul_le_mul_of_nonneg_right (hbound n) (pow_nonneg hr n)
    _ = C * (r / s) ^ n := by rw [div_pow]; ring

end ODE.ResonantCoefficients

/-- The power series of the regularized Frobenius residual. -/
theorem HasFPowerSeriesOnBall.hasSum_frobenius_residual
    {p q a : ℕ → ℂ} {Y : ℂ → ℂ} {r : ℝ≥0∞} {α z P Q : ℂ}
    (hY : HasFPowerSeriesOnBall Y (FormalMultilinearSeries.ofScalars ℂ a) 0 r)
    (hz : z ∈ Metric.eball (0 : ℂ) r)
    (hp : HasSum (fun n => p n * z ^ n) P)
    (hq : HasSum (fun n => q n * z ^ n) Q) :
    HasSum (fun n => ((α + n) * (α + n - 1) * a n +
      ∑ j ∈ Finset.range (n + 1), a j * ((α + j) * p (n - j) + q (n - j))) * z ^ n)
      (z ^ 2 * deriv (deriv Y) z + z * (2 * α + P) * deriv Y z +
        (α * (α - 1) + α * P + Q) * Y z) := by
  have h0 := hY.hasSum_mul_pow hz
  have h1 := hY.hasSum_z_mul_deriv hz
  have hz2 := hY.deriv_ofScalars.hasSum_z_mul_deriv hz
  have h2 : HasSum (fun n : ℕ => (n : ℂ) * (n - 1) * a n * z ^ n)
      (z ^ 2 * deriv (deriv Y) z) := by
    have hs : HasSum (fun n : ℕ =>
        (n + 1 : ℂ) * ((n + 1 : ℂ) - 1) * a (n + 1) * z ^ n)
        (z * deriv (deriv Y) z) := by
      convert hz2 using 1
      funext n
      ring
    have ht := HasSum.mul_pow_shift (c := fun n => (n : ℂ) * (n - 1) * a n)
      (by simpa only [Nat.cast_add, Nat.cast_one] using hs) (by simp)
    convert ht using 1
    ring
  have hE : HasSum (fun n : ℕ => (α + n) * a n * z ^ n)
      (z * deriv Y z + α * Y z) := by
    convert h1.add (h0.mul_left α) using 1
    funext n
    ring
  have hD : HasSum (fun n : ℕ => (α + n) * (α + n - 1) * a n * z ^ n)
      (z ^ 2 * deriv (deriv Y) z + 2 * α * (z * deriv Y z) + α * (α - 1) * Y z) := by
    convert (h2.add (h1.mul_left (2 * α))).add (h0.mul_left (α * (α - 1))) using 1
    funext n
    ring
  have hF := hp
  have hG := hq
  have hPE := hasSum_sum_range_mul_of_summable_norm hE.summable.norm hF.summable.norm
  have hQY := hasSum_sum_range_mul_of_summable_norm h0.summable.norm hG.summable.norm
  rw [hE.tsum_eq, hF.tsum_eq] at hPE
  rw [h0.tsum_eq, hG.tsum_eq] at hQY
  convert hD.add (hPE.add hQY) using 1
  · funext n
    have hconv :
        (∑ j ∈ Finset.range (n + 1), ((α + j) * a j * z ^ j) * (p (n - j) * z ^ (n - j))) +
        (∑ j ∈ Finset.range (n + 1), (a j * z ^ j) * (q (n - j) * z ^ (n - j))) =
        (∑ j ∈ Finset.range (n + 1), a j * ((α + j) * p (n - j) + q (n - j))) * z ^ n := by
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      have hpow : z ^ j * z ^ (n - j) = z ^ n := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
      calc
        _ = a j * ((α + j) * p (n - j) + q (n - j)) *
            (z ^ j * z ^ (n - j)) := by ring
        _ = _ := by rw [hpow]
    rw [hconv]
    ring
  · ring

/-- A regularized Frobenius equation determines its coefficient recurrence. -/
theorem HasFPowerSeriesOnBall.frobenius_coefficient_recurrence_of_equation
    {p q a : ℕ → ℂ} {Y P Q : ℂ → ℂ} {R : ℝ} {α : ℂ}
    (hY : HasFPowerSeriesOnBall Y (FormalMultilinearSeries.ofScalars ℂ a) 0
      (ENNReal.ofReal R))
    (hp : ∀ z : ℂ, ‖z‖ < R → HasSum (fun n => p n * z ^ n) (P z))
    (hq : ∀ z : ℂ, ‖z‖ < R → HasSum (fun n => q n * z ^ n) (Q z))
    (heq : ∀ z : ℂ, ‖z‖ < R → z ^ 2 * deriv (deriv Y) z +
      z * (2 * α + P z) * deriv Y z + (α * (α - 1) + α * P z + Q z) * Y z = 0) :
    ∀ n : ℕ, (α + n) * (α + n - 1) * a n +
      ∑ j ∈ Finset.range (n + 1), a j * ((α + j) * p (n - j) + q (n - j)) = 0 := by
  have hR : 0 < R := ENNReal.ofReal_pos.mp hY.r_pos
  have hs := Complex.powerSeries_coeff_eq_of_hasSum_ball hR
    (c := fun n => (α + n) * (α + n - 1) * a n +
      ∑ j ∈ Finset.range (n + 1), a j * ((α + j) * p (n - j) + q (n - j)))
    (d := fun _ => 0) (g := fun _ => 0) (fun z hz => ?_) (fun _ _ => by simp)
  · exact congrFun hs
  · have hball : z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal R) := by
      simpa only [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm,
        ENNReal.coe_lt_ofReal, coe_nnNorm] using hz
    simpa only [heq z hz] using hY.hasSum_frobenius_residual (α := α) hball (hp z hz) (hq z hz)


/-- A coefficient recurrence gives the regularized inhomogeneous Frobenius equation
for scalar power series, without excluding the center. -/
theorem HasFPowerSeriesOnBall.frobenius_equation_of_coefficient_recurrence
    {p q a b : ℕ → ℂ} {Y : ℂ → ℂ} {r : ℝ≥0∞} {α z P Q B : ℂ}
    (hY : HasFPowerSeriesOnBall Y (FormalMultilinearSeries.ofScalars ℂ a) 0 r)
    (hz : z ∈ Metric.eball (0 : ℂ) r)
    (hp : HasSum (fun n => p n * z ^ n) P)
    (hq : HasSum (fun n => q n * z ^ n) Q)
    (hb : HasSum (fun n => b n * z ^ n) B)
    (hrec : ∀ n : ℕ, (α + n) * (α + n - 1) * a n +
      ∑ j ∈ Finset.range (n + 1), a j * ((α + j) * p (n - j) + q (n - j)) = b n) :
    z ^ 2 * deriv (deriv Y) z + z * (2 * α + P) * deriv Y z +
      (α * (α - 1) + α * P + Q) * Y z = B := by
  have hs := hY.hasSum_frobenius_residual (α := α) hz hp hq
  simp only [hrec] at hs
  exact hs.unique hb



namespace ODE.ResonantCoefficients

/-- The convergent normalized resonant series solves the exact inhomogeneous equation
which cancels the logarithmic derivative source. -/
theorem normalized_equation {p q a : ℕ → ℂ} {Y : ℂ → ℂ}
    {α β : ℂ} {N : ℕ} {R : ℝ}
    (hp : ∀ z : ℂ, ‖z‖ < R → Summable (fun n => p n * z ^ n))
    (hq : ∀ z : ℂ, ‖z‖ < R → Summable (fun n => q n * z ^ n))
    (hY : HasFPowerSeriesOnBall Y (FormalMultilinearSeries.ofScalars ℂ a) 0 (ENNReal.ofReal R))
    (ha : a 0 = 1) (hβ : β * (β - 1) + p 0 * β + q 0 = 0)
    (hsum : α + β = 1 - p 0) (hN : α - β = N) {z : ℂ} (hz : ‖z‖ < R) :
    let S := sourceCoefficient p a α
    let c := logCoefficient p q S β N
    let B := fun w : ℂ => ∑' n, coefficient p q S β N c n * w ^ n
    let P := ∑' n : ℕ, p n * z ^ n
    let Q := ∑' n : ℕ, q n * z ^ n
    z ^ 2 * deriv (deriv B) z + z * (2 * β + P) * deriv B z +
      (β * (β - 1) + β * P + Q) * B z =
        -c * z ^ N * (2 * z * deriv Y z + (2 * α + P - 1) * Y z) := by
  intro S c B P Q
  let b := coefficient p q S β N c
  let f := fun n => -c * (if N ≤ n then S (n - N) else 0)
  have hsource : 2 * α + p 0 - 1 = (N : ℂ) := by linear_combination hsum + hN
  have hlin : 2 * β + p 0 - 1 = -(N : ℂ) := by linear_combination hsum - hN
  have hfactor (n : ℕ) : (β + n) * (β + n - 1) + p 0 * (β + n) + q 0 =
      (n : ℂ) * ((n : ℂ) - N) := by
    linear_combination hβ + (n : ℂ) * hlin
  have hS₀ : S 0 = (N : ℂ) := sourceCoefficient_zero p a α N ha hsource
  have hnorm : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n => ‖b n‖ * r ^ n) :=
    summable_norm_coefficient_mul_pow (α := α) (β := β) (N := N) hp hq hY ha hsource
  have hB : HasFPowerSeriesOnBall B (FormalMultilinearSeries.ofScalars ℂ b)
      0 (ENNReal.ofReal R) :=
    FormalMultilinearSeries.hasFPowerSeriesOnBall_tsum_mul_pow_of_summable_norm
      (ENNReal.ofReal_pos.mp hY.r_pos) hnorm
  have hball : z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal R) := by
    simpa only [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm,
      ENNReal.coe_lt_ofReal, coe_nnNorm] using hz
  have hS := hasSum_sourceCoefficient (α := α) hY hball (hp z hz).hasSum
  have hshift := (hS.mul_pow_shift_nat N).mul_left (-c)
  have hf : HasSum (fun n => f n * z ^ n)
      (-c * (z ^ N * (2 * z * deriv Y z + (2 * α + P - 1) * Y z))) := by
    simpa only [f, mul_assoc] using hshift
  have hrec (n : ℕ) : (β + n) * (β + n - 1) * b n +
      ∑ j ∈ Finset.range (n + 1), b j * ((β + j) * p (n - j) + q (n - j)) = f n := by
    have ht : (n : ℂ) * ((n : ℂ) - N) * b n =
        -(∑ j ∈ Finset.range n, b j * ((β + j) * p (n - j) + q (n - j))) -
          c * (if N ≤ n then S (n - N) else 0) :=
      coefficient_recurrence p q S β N hS₀ n
    rw [← hfactor n] at ht
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self]
    dsimp only [f]
    linear_combination ht
  have he := hB.frobenius_equation_of_coefficient_recurrence hball
    (hp z hz).hasSum (hq z hz).hasSum hf hrec
  linear_combination he

end ODE.ResonantCoefficients
