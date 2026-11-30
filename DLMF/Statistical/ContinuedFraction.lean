/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Confluent.Basic.IncompleteGamma
public import Mathlib.Algebra.ContinuedFractions.Basic
import DLMF.Confluent.TricomiRotated
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import DLMF.Confluent.IncompleteGamma
import Mathlib.Analysis.PSeries

/-!
# The continued fraction for `Γ(a,x)` (Temme §11.2.2; DLMF 8.9.2)

For real `a < 1` and `x > 0` this file proves that the convergents of Legendre's continued
fraction `Γ(a,x) = x^a e^{-x}/(x + (1-a)/(1 + 1/(x + (2-a)/(1 + 2/(x + ⋯)))))` converge to
`Γ(a,x)`. All partial numerators and denominators are then positive.

## Main definitions

* `gammaTail`: the tail integrals `J_m(σ) = ∫₀^∞ t^m (1+t)^σ e^{-xt} dt`.
* `positiveContFract`: the continued fraction `a₀/(b₀ + a₁/(b₁ + ⋯))` with zero integer part.
* `continuantScale`: the scaling `d₀ = 1`, `d₁ = a₀`, `d_{n+2} = a_{n+1} dₙ` that normalizes the
  continuants.
* `LegendreGammaContinuedFraction.numerator`, `LegendreGammaContinuedFraction.denominator`: the
  partial numerators `x^a e^{-x}, 1-a, 1, 2-a, 2, …` and denominators `x, 1, x, 1, …` of
  DLMF 8.9.2.
* `legendreGammaContinuedFraction`: the continued fraction of DLMF 8.9.2.
* `LegendreGammaContinuedFraction.tail`: its positive backward solution.

## Main results

* `upperIncompleteGamma_eq_gammaTail`: `Γ(a,x) = x^a e^{-x} J₀(a-1)`.
* `gammaTail_ibp`, `gammaTail_split`: `x J_m(σ) = 0^m + m J_{m-1}(σ) + σ J_m(σ-1)` and
  `J_n(σ) = J_n(σ-1) + J_{n+1}(σ-1)`.
* `positiveContFract_det`, `positiveContFract_error`: the determinant formula and the error
  bound.
* `tendsto_mul_of_seidelStern`: the Seidel–Stern growth lemma.
* `tendsto_convs_positiveContFract`: convergence of continued fractions with positive elements
  and a positive backward solution.
* `LegendreGammaContinuedFraction.tendsto_seidelSternSum`: the Seidel–Stern series of the
  `Γ(a,x)` fraction diverges.
* `tendsto_convs_legendreGammaContinuedFraction`: the continued fraction for `Γ(a,x)`
  (DLMF 8.9.2) for real `a < 1` and `x > 0`.

## Implementation notes

Integration by parts and the splitting `(1+t)^σ = (1+t)^{σ-1}(1+t)` provide a positive backward
solution `w` of the three-term recurrence of the fraction, with `Γ(a,x) = a₀ w₁ / w₀` (Temme's
Exercise 11.5 route, without Kummer's `U`). For the general convergence theorem, Pincherle-type
invariants and the determinant formula bound the error by `∏ a_k / (B_{m+1} B_m)`; scaling the
denominators reduces this to the Seidel–Stern growth lemma, which needs the divergence of
`∑ b_k d_k / d_{k+1}`. For the `Γ(a,x)` fraction, `d_{2j}/d_{2j+1} ≥ c/(j+1)`, so the divergence
follows from the harmonic series.

DLMF states convergence for every complex `a` and `|ph z| < π`; that form is
`DLMF.Confluent.upperIncompleteGamma_continuedFraction_complex`
(`DLMF.IncompleteGamma.BoundsFractions`).
The real case `a < 1`, `x > 0` proved here is the one where all elements are positive.
-/

public section

open Complex Filter Set MeasureTheory
open scoped Real Topology

noncomputable section

namespace DLMF.Statistical

/-- The tail integrals `J_m(σ) = ∫₀^∞ t^m (1+t)^σ e^{-xt} dt`; they converge for `x > 0`
(`integrableOn_gammaTail`). -/
@[expose]
def gammaTail (x σ : ℝ) (m : ℕ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), t ^ m * (1 + t) ^ σ * Real.exp (-x * t)

/-- The defining integral of `J_m(σ)`. -/
theorem gammaTail_def (x σ : ℝ) (m : ℕ) :
    gammaTail x σ m = ∫ t in Ioi (0 : ℝ), t ^ m * (1 + t) ^ σ * Real.exp (-x * t) := rfl

/-- `(1+t)^σ ≤ (1+t)^{⌈|σ|⌉}` for `t ≥ 0`. -/
theorem one_add_rpow_le_pow {t : ℝ} (ht : 0 ≤ t) (σ : ℝ) :
    (1 + t) ^ σ ≤ (1 + t) ^ (⌈|σ|⌉₊ : ℕ) := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith)
    ((le_abs_self σ).trans (Nat.le_ceil _))

/-- The tail integrands are integrable on `(0, ∞)` for `x > 0`. -/
theorem integrableOn_gammaTail {x : ℝ} (hx : 0 < x) (σ : ℝ) (m : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ m * (1 + t) ^ σ * Real.exp (-x * t)) (Ioi 0) := by
  have h := DLMF.Confluent.integrableOn_exp_mul_rpow_mul_one_add_pow (s := (m : ℝ))
    (by have := m.cast_nonneg (α := ℝ); linarith) hx ⌈|σ|⌉₊
  refine h.mono' ?_ ?_
  · have hc : ContinuousOn (fun t : ℝ => t ^ m * (1 + t) ^ σ * Real.exp (-x * t)) (Ioi 0) := by
      refine ContinuousOn.mul (ContinuousOn.mul (continuousOn_pow m) ?_) (by fun_prop)
      exact ContinuousOn.rpow_const (by fun_prop) (fun t ht => Or.inl (by
        have : (0 : ℝ) < t := ht
        linarith))
    exact hc.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_natCast]
    have := one_add_rpow_le_pow ht0.le σ
    have h1 : 0 ≤ t ^ m * Real.exp (-x * t) := by positivity
    nlinarith

/-- The tail integrals are positive. -/
theorem gammaTail_pos {x : ℝ} (hx : 0 < x) (σ : ℝ) (m : ℕ) : 0 < gammaTail x σ m := by
  have hpos : ∀ t ∈ Ioi (0 : ℝ), 0 < t ^ m * (1 + t) ^ σ * Real.exp (-x * t) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have : 0 < 1 + t := by linarith
    positivity
  rw [gammaTail, setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht =>
      (hpos t ht).le)) (integrableOn_gammaTail hx σ m)]
  have hsub : Ioi (0 : ℝ) ⊆ Function.support
      (fun t : ℝ => t ^ m * (1 + t) ^ σ * Real.exp (-x * t)) ∩ Ioi 0 :=
    fun t ht => ⟨(hpos t ht).ne', ht⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  simp


/-- The boundary term `t^m (1+t)^σ e^{-xt}` vanishes at infinity. -/
theorem tendsto_gammaTail_boundary_atTop {x : ℝ} (hx : 0 < x) (σ : ℝ) (m : ℕ) :
    Tendsto (fun t : ℝ => t ^ m * (1 + t) ^ σ * Real.exp (-x * t)) atTop (𝓝 0) := by
  set N := ⌈|σ|⌉₊
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((m + N : ℕ) : ℝ) x hx).const_mul
    ((2 : ℝ) ^ N)
  rw [mul_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht0 : (0 : ℝ) ≤ t := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_natCast]
  have h1 := one_add_rpow_le_pow ht0 σ
  have h2 : (1 + t) ^ N ≤ (2 * t) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
  rw [mul_pow, pow_add] at *
  have he : 0 ≤ Real.exp (-x * t) := (Real.exp_pos _).le
  have htm : 0 ≤ t ^ m := by positivity
  calc t ^ m * (1 + t) ^ σ * Real.exp (-x * t)
      ≤ t ^ m * (2 ^ N * t ^ N) * Real.exp (-x * t) := by gcongr; exact h1.trans h2
    _ = 2 ^ N * (t ^ m * t ^ N * Real.exp (-x * t)) := by ring

/-- Integration by parts: `x J_m(σ) = 0^m + m J_{m-1}(σ) + σ J_m(σ-1)`. -/
theorem gammaTail_ibp {x : ℝ} (hx : 0 < x) (σ : ℝ) (m : ℕ) :
    x * gammaTail x σ m = (0 : ℝ) ^ m + m * gammaTail x σ (m - 1) + σ * gammaTail x (σ - 1) m := by
  set u : ℝ → ℝ := fun t => t ^ m * (1 + t) ^ σ
  set u' : ℝ → ℝ := fun t => m * t ^ (m - 1) * (1 + t) ^ σ + t ^ m * (σ * (1 + t) ^ (σ - 1))
  set v : ℝ → ℝ := fun t => -(Real.exp (-x * t) / x)
  set v' : ℝ → ℝ := fun t => Real.exp (-x * t)
  have hu : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt u (u' t) t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have h1 : HasDerivAt (fun t : ℝ => (1 + t) ^ σ) (σ * (1 + t) ^ (σ - 1)) t := by
      have := ((hasDerivAt_id t).const_add 1).rpow_const (p := σ) (Or.inl (by
        show (1 : ℝ) + id t ≠ 0; simp; linarith))
      simpa using this
    exact (hasDerivAt_pow m t).mul h1
  have hv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt v (v' t) t := by
    intro t _
    have := ((hasDerivAt_id t).const_mul (-x)).exp.div_const x |>.neg
    refine this.congr_deriv ?_
    simp only [v', id]; field_simp
  have hI1 := integrableOn_gammaTail hx σ m
  have hI2 := integrableOn_gammaTail hx σ (m - 1)
  have hI3 := integrableOn_gammaTail hx (σ - 1) m
  have huv' : IntegrableOn (u * v') (Ioi 0) := by
    refine hI1.congr_fun (fun t _ => ?_) measurableSet_Ioi; simp only [Pi.mul_apply, u, v']
  have hu'v : IntegrableOn (u' * v) (Ioi 0) := by
    have : IntegrableOn (fun t : ℝ => -(1 / x) * ((m : ℝ) * (t ^ (m - 1) * (1 + t) ^ σ *
        Real.exp (-x * t)) + σ * (t ^ m * (1 + t) ^ (σ - 1) * Real.exp (-x * t)))) (Ioi 0) :=
      ((hI2.const_mul (m : ℝ)).add (hI3.const_mul σ)).const_mul (-(1 / x))
    refine IntegrableOn.congr_fun this (fun t _ => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply, u', v]; field_simp
  have hzero : Tendsto (u * v) (𝓝[>] 0) (𝓝 (-((0 : ℝ) ^ m / x))) := by
    have hc : ContinuousAt (fun t : ℝ => u t * v t) 0 := by
      simp only [u, v]
      refine ContinuousAt.mul (ContinuousAt.mul (continuous_pow m).continuousAt ?_) (by fun_prop)
      exact (Real.continuousAt_rpow_const _ _ (Or.inl (by norm_num))).comp (by fun_prop)
    have h0 : u 0 * v 0 = -((0 : ℝ) ^ m / x) := by simp [u, v, div_eq_mul_inv]
    rw [← h0]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hinf : Tendsto (u * v) atTop (𝓝 0) := by
    have := (tendsto_gammaTail_boundary_atTop hx σ m).div_const x |>.neg
    simp only [zero_div, neg_zero] at this
    refine this.congr fun t => ?_
    simp only [Pi.mul_apply, u, v]; ring
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v hzero hinf
  have hsplit : ∫ t in Ioi (0 : ℝ), u' t * v t =
      -(1 / x) * (m * gammaTail x σ (m - 1) + σ * gammaTail x (σ - 1) m) := by
    rw [gammaTail, gammaTail, ← integral_const_mul, ← integral_const_mul, ← integral_add
      (hI2.const_mul _) (hI3.const_mul _), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [u', v]; field_simp
  rw [hsplit] at hibp
  have hJ : gammaTail x σ m = ∫ t in Ioi (0 : ℝ), u t * v' t := rfl
  rw [hJ, hibp]
  field_simp
  ring


/-- The shift `s = 1 + t` on `(1, ∞)`. -/
theorem integral_Ioi_one_eq_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) : ∫ s in Ioi (1 : ℝ), g s = ∫ t in Ioi (0 : ℝ), g (1 + t) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have h : ∀ t : ℝ, (Ioi (0 : ℝ)).indicator (fun t => g (1 + t)) t =
      (Ioi (1 : ℝ)).indicator g (1 + t) := by
    intro t
    by_cases ht : 0 < t
    · rw [indicator_of_mem (show t ∈ Ioi 0 from ht),
        indicator_of_mem (show 1 + t ∈ Ioi 1 by simp [ht])]
    · rw [indicator_of_notMem (show t ∉ Ioi 0 from ht),
        indicator_of_notMem (show 1 + t ∉ Ioi 1 by simpa using ht)]
  simp_rw [h]
  exact (integral_add_left_eq_self (fun u => (Ioi (1 : ℝ)).indicator g u) 1).symm

/-- `Γ(a,x) = x^a e^{-x} ∫₀^∞ (1+t)^{a-1} e^{-xt} dt` for real `a` and `x > 0`. -/
theorem upperIncompleteGamma_eq_gammaTail (a : ℝ) {x : ℝ} (hx : 0 < x) :
    DLMF.Confluent.upperIncompleteGamma (a : ℂ) (x : ℂ) =
      ((x ^ a * Real.exp (-x) * gammaTail x (a - 1) 0 : ℝ) : ℂ) := by
  rw [DLMF.Confluent.upperIncompleteGamma_eq_cpow_mul_integral_Ioi_one _ hx,
      integral_Ioi_one_eq_shift,
    gammaTail, ← ofReal_cpow hx.le]
  push_cast
  rw [← integral_complex_ofReal, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : (0 : ℝ) < t := ht
  simp only [Complex.real_smul]
  rw [show (1 : ℂ) + t = ((1 + t : ℝ) : ℂ) by push_cast; ring,
    show (a : ℂ) - 1 = ((a - 1 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow (by linarith)]
  push_cast
  rw [show -(x : ℂ) * (1 + t) = -x + -x * t by ring, Complex.exp_add]
  ring


/-! ### Positive continued fractions -/

/-- The generalized continued fraction `a₀/(b₀ + a₁/(b₁ + ⋯))` with zero integer part and
partial numerators `aₖ`, partial denominators `bₖ`. It is used with positive elements, but
defined for all real sequences. -/
@[expose]
def positiveContFract (a b : ℕ → ℝ) : GenContFract ℝ where
  h := 0
  s := Stream'.Seq.ofStream fun k => ⟨a k, b k⟩

/-- The integer part of `positiveContFract a b` is `0`. -/
@[simp] theorem positiveContFract_h (a b : ℕ → ℝ) : (positiveContFract a b).h = 0 := rfl

/-- The `k`-th pair of `positiveContFract a b` is `⟨a k, b k⟩`. -/
theorem positiveContFract_s_get? (a b : ℕ → ℝ) (k : ℕ) :
    (positiveContFract a b).s.get? k = some ⟨a k, b k⟩ := rfl

/-- `A₀ = 0`. -/
theorem positiveContFract_nums_zero (a b : ℕ → ℝ) : (positiveContFract a b).nums 0 = 0 := rfl
/-- `B₀ = 1`. -/
theorem positiveContFract_dens_zero (a b : ℕ → ℝ) : (positiveContFract a b).dens 0 = 1 :=
  GenContFract.zeroth_den_eq_one

/-- `A₁ = a₀`. -/
theorem positiveContFract_nums_one (a b : ℕ → ℝ) : (positiveContFract a b).nums 1 = a 0 := by
  rw [GenContFract.first_num_eq (g := positiveContFract a b) (gp := ⟨a 0, b 0⟩) rfl]
  simp [positiveContFract]

/-- `B₁ = b₀`. -/
theorem positiveContFract_dens_one (a b : ℕ → ℝ) : (positiveContFract a b).dens 1 = b 0 :=
  GenContFract.first_den_eq (g := positiveContFract a b) (gp := ⟨a 0, b 0⟩) rfl

/-- The numerator recurrence. -/
theorem positiveContFract_nums_step (a b : ℕ → ℝ) (n : ℕ) :
    (positiveContFract a b).nums (n + 2) =
      b (n + 1) * (positiveContFract a b).nums (n + 1) +
        a (n + 1) * (positiveContFract a b).nums n :=
  GenContFract.nums_recurrence (g := positiveContFract a b) (n := n)
    (gp := ⟨a (n + 1), b (n + 1)⟩) rfl rfl rfl

/-- The denominator recurrence. -/
theorem positiveContFract_dens_step (a b : ℕ → ℝ) (n : ℕ) :
    (positiveContFract a b).dens (n + 2) =
      b (n + 1) * (positiveContFract a b).dens (n + 1) +
        a (n + 1) * (positiveContFract a b).dens n :=
  GenContFract.dens_recurrence (g := positiveContFract a b) (n := n)
    (gp := ⟨a (n + 1), b (n + 1)⟩) rfl rfl rfl


section General

variable {a b w : ℕ → ℝ}


/-- Pincherle-type invariants: a backward solution `w` of the recurrence pairs with the
numerators and denominators. -/
theorem positiveContFract_invariant (hw : ∀ k, w k = b k * w (k + 1) + a (k + 1) * w (k + 2))
    (m : ℕ) :
    (positiveContFract a b).nums (m + 1) * w (m + 1) +
        a (m + 1) * (positiveContFract a b).nums m * w (m + 2) = a 0 * w 1 ∧
      (positiveContFract a b).dens (m + 1) * w (m + 1) +
        a (m + 1) * (positiveContFract a b).dens m * w (m + 2) = w 0 := by
  induction m with
  | zero =>
    rw [positiveContFract_nums_one, positiveContFract_nums_zero, positiveContFract_dens_one,
      positiveContFract_dens_zero, hw 0]
    constructor <;> ring
  | succ m ih =>
    rw [positiveContFract_nums_step, positiveContFract_dens_step]
    constructor
    · rw [← ih.1, hw (m + 1)]; ring
    · rw [← ih.2, hw (m + 1)]; ring

/-- The determinant formula `N_{m+1} D_m - D_{m+1} N_m = (-1)^m ∏_{k ≤ m} a_k`. -/
theorem positiveContFract_det (m : ℕ) :
    (positiveContFract a b).nums (m + 1) * (positiveContFract a b).dens m -
        (positiveContFract a b).dens (m + 1) * (positiveContFract a b).nums m =
      (-1) ^ m * ∏ k ∈ Finset.range (m + 1), a k := by
  induction m with
  | zero =>
    rw [positiveContFract_nums_one, positiveContFract_nums_zero, positiveContFract_dens_one,
      positiveContFract_dens_zero]
    simp
  | succ m ih =>
    rw [positiveContFract_nums_step, positiveContFract_dens_step, Finset.prod_range_succ]
    linear_combination (-a (m + 1)) * ih

/-- With positive elements the denominators are positive. -/
theorem positiveContFract_dens_pos (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k) (m : ℕ) :
    0 < (positiveContFract a b).dens m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | _ | m
    · rw [positiveContFract_dens_zero]; norm_num
    · rw [positiveContFract_dens_one]; exact hb 0
    · rw [positiveContFract_dens_step]
      have := ih (m + 1) (by omega)
      have := ih m (by omega)
      have := ha (m + 1)
      have := hb (m + 1)
      positivity

/-- The error of the `(m+1)`-st convergent is at most `∏_{k ≤ m} a_k / (D_{m+1} D_m)`. -/
theorem positiveContFract_error (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k) (hwpos : ∀ k, 0 < w k)
    (hw : ∀ k, w k = b k * w (k + 1) + a (k + 1) * w (k + 2)) (m : ℕ) :
    |a 0 * w 1 / w 0 -
        (positiveContFract a b).nums (m + 1) / (positiveContFract a b).dens (m + 1)| ≤
      (∏ k ∈ Finset.range (m + 1), a k) /
        ((positiveContFract a b).dens (m + 1) * (positiveContFract a b).dens m) := by
  obtain ⟨h1, h2⟩ := positiveContFract_invariant hw m
  have hdet := positiveContFract_det (a := a) (b := b) m
  have hD1 := positiveContFract_dens_pos ha hb (m + 1)
  have hD0 := positiveContFract_dens_pos ha hb m
  have hw0 := hwpos 0
  have hP : 0 < ∏ k ∈ Finset.range (m + 1), a k := Finset.prod_pos fun k _ => ha k
  -- the exact error
  have herr : a 0 * w 1 / w 0 -
      (positiveContFract a b).nums (m + 1) / (positiveContFract a b).dens (m + 1) =
      -(a (m + 1) * w (m + 2) * ((-1) ^ m * ∏ k ∈ Finset.range (m + 1), a k)) /
        (w 0 * (positiveContFract a b).dens (m + 1)) := by
    rw [← hdet]
    field_simp
    linear_combination -((positiveContFract a b).dens (m + 1)) * h1 +
      (positiveContFract a b).nums (m + 1) * h2
  have hbound : a (m + 1) * w (m + 2) ≤ w 0 / (positiveContFract a b).dens m := by
    rw [le_div_iff₀ hD0]
    have := mul_pos (positiveContFract_dens_pos ha hb (m + 1)) (hwpos (m + 1))
    nlinarith
  have habs : |(-1 : ℝ) ^ m * ∏ k ∈ Finset.range (m + 1), a k| =
      ∏ k ∈ Finset.range (m + 1), a k := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hP]
  rw [herr, abs_div, abs_neg, abs_mul, abs_mul, habs, abs_of_pos (ha _), abs_of_pos (hwpos _),
    abs_of_pos (mul_pos hw0 hD1)]
  rw [div_le_div_iff₀ (mul_pos hw0 hD1) (mul_pos hD1 hD0)]
  have := mul_le_mul_of_nonneg_right hbound hP.le
  rw [div_mul_eq_mul_div, le_div_iff₀ hD0] at this
  nlinarith

/-- **Seidel–Stern growth**: if `q_{n+2} = β_{n+1} q_{n+1} + q_n` with `β ≥ 0`, `q₀, q₁ > 0` and
`∑ βₙ = ∞`, then `q_{n+1} q_n → ∞`. -/
theorem tendsto_mul_of_seidelStern {q β : ℕ → ℝ} (hβ : ∀ n, 0 ≤ β n) (hq0 : 0 < q 0)
    (hq1 : 0 < q 1) (hrec : ∀ n, q (n + 2) = β (n + 1) * q (n + 1) + q n)
    (hdiv : Tendsto (fun n => ∑ k ∈ Finset.range n, β k) atTop atTop) :
    Tendsto (fun n => q (n + 1) * q n) atTop atTop := by
  set c := min (q 0) (q 1)
  have hc : 0 < c := lt_min hq0 hq1
  have hlow : ∀ n, c ≤ q n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | _ | n
      · exact min_le_left _ _
      · exact min_le_right _ _
      · rw [hrec]
        have h1 := ih (n + 1) (by omega)
        have h2 := ih n (by omega)
        have := mul_nonneg (hβ (n + 1)) (hc.le.trans h1)
        linarith
  have hsum : ∀ n, c * (∑ k ∈ Finset.range (n + 1), β k - β 0) ≤ q (n + 1) + q n := by
    intro n
    induction n with
    | zero => simp; linarith [hlow 0, hlow 1]
    | succ n ih =>
      rw [Finset.sum_range_succ, hrec]
      have := mul_le_mul_of_nonneg_left (hlow (n + 1)) (hβ (n + 1))
      nlinarith
  have hprod : ∀ n, c / 2 * (c * (∑ k ∈ Finset.range (n + 1), β k - β 0)) ≤ q (n + 1) * q n := by
    intro n
    have h1 := hlow n
    have h2 := hlow (n + 1)
    have h3 := hsum n
    rcases le_total (q n) (q (n + 1)) with h | h
    · nlinarith
    · nlinarith
  refine tendsto_atTop_mono hprod ?_
  refine Tendsto.const_mul_atTop (by positivity) (Tendsto.const_mul_atTop hc ?_)
  exact tendsto_atTop_add_const_right _ _ ((hdiv.comp (tendsto_add_atTop_nat 1)))

/-- The scaling `d₀ = 1`, `d₁ = a₀`, `d_{n+2} = a_{n+1} d_n` that normalizes the continuants;
`d_{m+1} d_m = ∏_{k ≤ m} a_k` (`continuantScale_mul`). -/
@[expose]
def continuantScale (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => a 0
  | n + 2 => a (n + 1) * continuantScale a n

/-- `d₀ = 1`. -/
@[simp] theorem continuantScale_zero (a : ℕ → ℝ) : continuantScale a 0 = 1 := rfl

/-- `d₁ = a₀`. -/
@[simp] theorem continuantScale_one (a : ℕ → ℝ) : continuantScale a 1 = a 0 := rfl

/-- `d_{n+2} = a_{n+1} d_n`. -/
theorem continuantScale_add_two (a : ℕ → ℝ) (n : ℕ) :
    continuantScale a (n + 2) = a (n + 1) * continuantScale a n := rfl

/-- The scaling is positive for positive partial numerators. -/
theorem continuantScale_pos (ha : ∀ k, 0 < a k) (n : ℕ) : 0 < continuantScale a n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp [continuantScale]
    · exact ha 0
    · have := ih n (by omega); have := ha (n + 1); simp only [continuantScale]; positivity

/-- `d_{m+1} d_m = ∏_{k ≤ m} a_k`. -/
theorem continuantScale_mul (a : ℕ → ℝ) (m : ℕ) :
    continuantScale a (m + 1) * continuantScale a m = ∏ k ∈ Finset.range (m + 1), a k := by
  induction m with
  | zero => simp [continuantScale]
  | succ m ih => rw [Finset.prod_range_succ, ← ih]; simp only [continuantScale]; ring

/-- **Convergence of positive continued fractions** with a positive backward solution `w`:
if `∑ bₙ dₙ/d_{n+1} = ∞` the convergents tend to `a₀ w₁ / w₀`. -/
theorem tendsto_convs_positiveContFract (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k)
    (hwpos : ∀ k, 0 < w k)
    (hw : ∀ k, w k = b k * w (k + 1) + a (k + 1) * w (k + 2))
    (hdiv : Tendsto (fun n => ∑ k ∈ Finset.range n,
      b k * continuantScale a k / continuantScale a (k + 1))
      atTop atTop) :
    Tendsto (positiveContFract a b).convs atTop (𝓝 (a 0 * w 1 / w 0)) := by
  set q : ℕ → ℝ := fun n => (positiveContFract a b).dens n / continuantScale a n
  have hq : ∀ n, 0 < q n := fun n =>
    div_pos (positiveContFract_dens_pos ha hb n) (continuantScale_pos ha n)
  have hrec : ∀ n, q (n + 2) =
      b (n + 1) * continuantScale a (n + 1) / continuantScale a (n + 2) * q (n + 1) +
      q n := by
    intro n
    have h1 := continuantScale_pos ha n
    have h2 := continuantScale_pos ha (n + 1)
    have h3 := ha (n + 1)
    simp only [q]
    rw [positiveContFract_dens_step,
      show continuantScale a (n + 2) = a (n + 1) * continuantScale a n from rfl]
    field_simp
  have hgrow := tendsto_mul_of_seidelStern (q := q)
    (fun n => (div_pos (mul_pos (hb n) (continuantScale_pos ha n))
      (continuantScale_pos ha (n + 1))).le)
    (hq 0) (hq 1) hrec hdiv
  have hinv : Tendsto (fun n => 1 / (q (n + 1) * q n)) atTop (𝓝 0) := by
    refine hgrow.inv_tendsto_atTop.congr fun n => ?_
    simp [one_div]
  show Tendsto (fun n => (positiveContFract a b).convs n) atTop _
  rw [← tendsto_add_atTop_iff_nat 1]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hinv
  have herr := positiveContFract_error ha hb hwpos hw n
  rw [Real.norm_eq_abs, abs_sub_comm]
  have hconv : (positiveContFract a b).convs (n + 1) =
      (positiveContFract a b).nums (n + 1) / (positiveContFract a b).dens (n + 1) := rfl
  rw [hconv]
  refine herr.trans (le_of_eq ?_)
  have h1 := continuantScale_pos ha n
  have h2 := continuantScale_pos ha (n + 1)
  have hD1 := positiveContFract_dens_pos ha hb (n + 1)
  have hD0 := positiveContFract_dens_pos ha hb n
  rw [← continuantScale_mul]
  simp only [q]
  field_simp

end General

/-! ### The continued fraction for `Γ(a,x)` -/

/-- `J_n(σ) = J_n(σ-1) + J_{n+1}(σ-1)`, from `(1+t)^σ = (1+t)^{σ-1}(1+t)`. -/
theorem gammaTail_split {x : ℝ} (hx : 0 < x) (σ : ℝ) (n : ℕ) :
    gammaTail x σ n = gammaTail x (σ - 1) n + gammaTail x (σ - 1) (n + 1) := by
  rw [gammaTail, gammaTail, gammaTail, ← integral_add (integrableOn_gammaTail hx _ _)
    (integrableOn_gammaTail hx _ _)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : (0 : ℝ) < t := ht
  have h1 : (1 + t) ^ σ = (1 + t) ^ (σ - 1) * (1 + t) := by
    rw [Real.rpow_sub_one (by linarith)]; field_simp
  rw [h1]; ring

namespace LegendreGammaContinuedFraction

/-- The partial numerators `x^a e^{-x}, 1-a, 1, 2-a, 2, 3-a, 3, …` of Legendre's continued
fraction for `Γ(a,x)` (DLMF 8.9.2): `a₀ = x^a e^{-x}`, `a_{2n+1} = n+1-a`, `a_{2n+2} = n+1`. -/
@[expose]
def numerator (α x : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then x ^ α * Real.exp (-x)
  else if k % 2 = 1 then ((k / 2 : ℕ) : ℝ) + 1 - α else ((k / 2 : ℕ) : ℝ)

/-- The partial denominators `x, 1, x, 1, …` of Legendre's continued fraction for `Γ(a,x)`
(DLMF 8.9.2). -/
@[expose]
def denominator (x : ℝ) (k : ℕ) : ℝ := if k % 2 = 0 then x else 1

/-- The defining formula of the partial numerators. -/
theorem numerator_def (α x : ℝ) (k : ℕ) :
    numerator α x k = if k = 0 then x ^ α * Real.exp (-x)
      else if k % 2 = 1 then ((k / 2 : ℕ) : ℝ) + 1 - α else ((k / 2 : ℕ) : ℝ) := rfl

/-- The defining formula of the partial denominators. -/
theorem denominator_def (x : ℝ) (k : ℕ) : denominator x k = if k % 2 = 0 then x else 1 := rfl

/-- `a₀ = x^a e^{-x}`. -/
@[simp] theorem numerator_zero (α x : ℝ) : numerator α x 0 = x ^ α * Real.exp (-x) := rfl

/-- The backward solution `w = (1, J₀(a-1), J₀(a-2), J₁(a-2)/1!, J₁(a-3)/1!, …)` of the
three-term recurrence of the continued fraction (`tail_recurrence`); `Γ(a,x) = a₀ w₁/w₀`. -/
@[expose]
def tail (α x : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => if k % 2 = 0 then gammaTail x (α - 1 - (k / 2 : ℕ)) (k / 2) / (k / 2).factorial
      else gammaTail x (α - 2 - (k / 2 : ℕ)) (k / 2) / (k / 2).factorial

/-- `w₀ = 1`. -/
@[simp] theorem tail_zero (α x : ℝ) : tail α x 0 = 1 := rfl

/-- The backward solution is positive for `x > 0`. -/
theorem tail_pos {α x : ℝ} (hx : 0 < x) (k : ℕ) : 0 < tail α x k := by
  rcases k with _ | k
  · simp [tail]
  · simp only [tail]
    have := Nat.factorial_pos (k / 2)
    split_ifs <;> exact div_pos (gammaTail_pos hx _ _) (by exact_mod_cast this)

/-- `w_{2n+1} = J_n(a-1-n)/n!`. -/
theorem tail_two_mul_add_one (α x : ℝ) (n : ℕ) :
    tail α x (2 * n + 1) = gammaTail x (α - 1 - n) n / n.factorial := by
  simp only [tail]
  rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), show 2 * n / 2 = n by omega]

/-- `w_{2n+2} = J_n(a-2-n)/n!`. -/
theorem tail_two_mul_add_two (α x : ℝ) (n : ℕ) :
    tail α x (2 * n + 2) = gammaTail x (α - 2 - n) n / n.factorial := by
  rw [show 2 * n + 2 = (2 * n + 1) + 1 by ring]
  simp only [tail]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), show (2 * n + 1) / 2 = n by omega]

/-- `a_{2n+1} = n+1-a`. -/
theorem numerator_two_mul_add_one (α x : ℝ) (n : ℕ) : numerator α x (2 * n + 1) = n + 1 - α := by
  simp only [numerator]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_left_of_eq_true _ _ (eq_true (by omega)), show (2 * n + 1) / 2 = n by omega]

/-- `a_{2n+2} = n+1`. -/
theorem numerator_two_mul_add_two (α x : ℝ) (n : ℕ) : numerator α x (2 * n + 2) = n + 1 := by
  simp only [numerator]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega)), show (2 * n + 2) / 2 = n + 1 by omega]
  push_cast; ring

/-- `b_{2n} = x`. -/
theorem denominator_two_mul (x : ℝ) (n : ℕ) : denominator x (2 * n) = x := by
  simp only [denominator]; rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]

/-- `b_{2n+1} = 1`. -/
theorem denominator_two_mul_add_one (x : ℝ) (n : ℕ) : denominator x (2 * n + 1) = 1 := by
  simp only [denominator]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

/-- The backward recurrence `w_k = b_k w_{k+1} + a_{k+1} w_{k+2}`, from integration by parts
and `(1+t)^σ = (1+t)^{σ-1}(1+t)`. -/
theorem tail_recurrence {α x : ℝ} (hx : 0 < x) (k : ℕ) :
    tail α x k = denominator x k * tail α x (k + 1) +
      numerator α x (k + 1) * tail α x (k + 2) := by
  rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
  · rcases n with _ | m
    · -- `1 = x J₀(a-1) + (1-a) J₀(a-2)`
      have h := gammaTail_ibp hx (α - 1) 0
      have h1 := tail_two_mul_add_one α x 0
      have h2 := tail_two_mul_add_two α x 0
      have h3 := numerator_two_mul_add_one α x 0
      have h4 := denominator_two_mul x 0
      simp only [mul_zero, zero_add] at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      simp only [tail]
      norm_num at h ⊢
      rw [show α - 1 - 1 = α - 2 by ring] at h
      linarith
    · -- `k = 2m+2`: `(m+1) B_m = x A_{m+1} + (m+2-a) B_{m+1}`
      have h := gammaTail_ibp hx (α - 2 - m) (m + 1)
      rw [tail_two_mul_add_two α x (m + 1), tail_two_mul_add_one α x (m + 1),
        numerator_two_mul_add_one,
        denominator_two_mul, show 2 * (m + 1) = 2 * m + 2 by ring, tail_two_mul_add_two]
      rw [show (m + 1) - 1 = m by omega, pow_succ, mul_zero, zero_add] at h
      rw [Nat.factorial_succ]
      push_cast at h ⊢
      have hf : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
      rw [show α - 1 - (m + 1) = α - 2 - m by ring, show α - 2 - (m + 1) = α - 2 - m - 1 by ring]
      field_simp
      linear_combination -h
  · -- `k = 2n+1`: `A_n = B_n + A_{n+1}`
    have h := gammaTail_split hx (α - 1 - n) n
    rw [show 2 * n + 1 + 1 = 2 * n + 2 by ring, show 2 * n + 1 + 2 = 2 * (n + 1) + 1 by ring,
      tail_two_mul_add_one, tail_two_mul_add_two, tail_two_mul_add_one, numerator_two_mul_add_two,
      denominator_two_mul_add_one, Nat.factorial_succ]
    push_cast
    rw [show α - 1 - (n + 1) = α - 1 - n - 1 by ring, show α - 2 - n = α - 1 - n - 1 by ring]
    have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    field_simp
    linear_combination h

/-- The partial numerators are positive for `a < 1`, `x > 0`. -/
theorem numerator_pos {α x : ℝ} (hα : α < 1) (hx : 0 < x) (k : ℕ) : 0 <
    numerator α x k := by
  simp only [numerator]
  split_ifs with h0 h1
  · positivity
  · have := (k / 2 : ℕ).cast_nonneg (α := ℝ); linarith
  · have : 0 < k / 2 := by omega
    exact_mod_cast this

/-- The partial denominators are positive. -/
theorem denominator_pos {x : ℝ} (hx : 0 < x) (k : ℕ) : 0 < denominator x k := by
  simp only [denominator]; split_ifs <;> linarith

/-- `d_{2j} = ∏_{i<j} (i+1-a)`. -/
theorem continuantScale_numerator_two_mul (α x : ℝ) (j : ℕ) :
    continuantScale (numerator α x) (2 * j) = ∏ i ∈ Finset.range j, ((i : ℝ) + 1 - α) := by
  induction j with
  | zero => simp [continuantScale]
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, show continuantScale (numerator α x) (2 * j + 2) =
      numerator α x (2 * j + 1) * continuantScale (numerator α x) (2 * j) from rfl, ih,
      numerator_two_mul_add_one, Finset.prod_range_succ]
    ring

/-- `d_{2j+1} = x^a e^{-x} j!`. -/
theorem continuantScale_numerator_two_mul_add_one (α x : ℝ) (j : ℕ) :
    continuantScale (numerator α x) (2 * j + 1) = x ^ α * Real.exp (-x) * j.factorial := by
  induction j with
  | zero => simp [continuantScale, numerator]
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by ring, show continuantScale (numerator α x)
      (2 * j + 1 + 2) = numerator α x (2 * j + 2) * continuantScale (numerator α x) (2 * j + 1)
      from rfl, ih, numerator_two_mul_add_two, Nat.factorial_succ]
    push_cast; ring

/-- `∏_{i<j} (i+1-a)/(i+1) ≥ (1-a)/j` for `a ≤ 1`, `j ≥ 1`. -/
theorem div_le_prod_div_factorial {α : ℝ} (hα : α ≤ 1) (j : ℕ) :
    (1 - α) / (j + 1) ≤ (∏ i ∈ Finset.range (j + 1), ((i : ℝ) + 1 - α)) / (j + 1).factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, Nat.factorial_succ]
    push_cast
    have hj : (0 : ℝ) < j + 1 := by positivity
    have hP : 0 ≤ (∏ i ∈ Finset.range (j + 1), ((i : ℝ) + 1 - α)) / (j + 1).factorial := by
      linarith [div_nonneg (by linarith : (0 : ℝ) ≤ 1 - α) hj.le]
    have hf : (0 : ℝ) < (j + 1).factorial := by exact_mod_cast Nat.factorial_pos _
    have hq : 0 < ((j : ℝ) + 1 + 1 - α) := by linarith
    calc (1 - α) / ((j : ℝ) + 1 + 1)
        ≤ (1 - α) / (j + 1) * (((j : ℝ) + 1 + 1 - α) / (j + 1 + 1)) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
          have h0 : (0 : ℝ) ≤ 1 - α := by linarith
          nlinarith [mul_nonneg (mul_nonneg h0 h0) (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1 + 1)]
      _ ≤ (∏ i ∈ Finset.range (j + 1), ((i : ℝ) + 1 - α)) / (j + 1).factorial *
          (((j : ℝ) + 1 + 1 - α) / (j + 1 + 1)) := by gcongr
      _ = _ := by field_simp

/-- The Seidel–Stern series of the `Γ(a,x)` fraction diverges. -/
theorem tendsto_seidelSternSum {α x : ℝ} (hα : α < 1) (hx : 0 < x) :
    Tendsto (fun n => ∑ k ∈ Finset.range n, denominator x k *
      continuantScale (numerator α x) k / continuantScale (numerator α x) (k + 1)) atTop atTop := by
  set β : ℕ → ℝ := fun k => denominator x k * continuantScale (numerator α x) k /
    continuantScale (numerator α x) (k + 1)
  have hβ : ∀ k, 0 ≤ β k := fun k => (div_pos (mul_pos (denominator_pos hx k)
    (continuantScale_pos (numerator_pos hα hx) k))
      (continuantScale_pos (numerator_pos hα hx) (k + 1))).le
  set c₀ := x ^ α * Real.exp (-x)
  have hc₀ : 0 < c₀ := by positivity
  set κ := min 1 (1 - α)
  have hκ : 0 < κ := lt_min one_pos (by linarith)
  -- even terms are at least `x κ / (c₀ (j+1))`
  have heven : ∀ j : ℕ, x * κ / c₀ * (1 / ((j : ℝ) + 1)) ≤ β (2 * j) := by
    intro j
    simp only [β]
    rw [denominator_two_mul, continuantScale_numerator_two_mul,
      continuantScale_numerator_two_mul_add_one]
    have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos _
    have hr : κ / ((j : ℝ) + 1) ≤ (∏ i ∈ Finset.range j, ((i : ℝ) + 1 - α)) / j.factorial := by
      rcases j with _ | j
      · simp; exact min_le_left _ _
      · have := div_le_prod_div_factorial hα.le j
        push_cast at this ⊢
        refine le_trans ?_ this
        have h1 : κ ≤ 1 - α := min_le_right _ _
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
    calc x * κ / c₀ * (1 / ((j : ℝ) + 1)) = x / c₀ * (κ / ((j : ℝ) + 1)) := by ring
      _ ≤ x / c₀ * ((∏ i ∈ Finset.range j, ((i : ℝ) + 1 - α)) / j.factorial) := by gcongr
      _ = _ := by field_simp; simp only [c₀]; ring
  have hpair : ∀ N, ∑ j ∈ Finset.range N, β (2 * j) ≤ ∑ k ∈ Finset.range (2 * N), β k := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, show 2 * (N + 1) = 2 * N + 1 + 1 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ]
      linarith [hβ (2 * N + 1)]
  have hharm := (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop
    (show 0 < x * κ / c₀ by positivity))
  rw [tendsto_atTop_atTop] at hharm ⊢
  intro M
  obtain ⟨N, hN⟩ := hharm M
  refine ⟨2 * N, fun n hn => ?_⟩
  have h1 := hN N le_rfl
  rw [Finset.mul_sum] at h1
  have h2 : ∑ i ∈ Finset.range N, x * κ / c₀ * (1 / ((i : ℝ) + 1)) ≤
      ∑ j ∈ Finset.range N, β (2 * j) := Finset.sum_le_sum fun j _ => heven j
  have h3 : ∑ k ∈ Finset.range (2 * N), β k ≤ ∑ k ∈ Finset.range n, β k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun k _ _ => hβ k
  linarith [hpair N]

end LegendreGammaContinuedFraction

open LegendreGammaContinuedFraction in
/-- Legendre's continued fraction
`Γ(a,x) = x^a e^{-x}/(x + (1-a)/(1 + 1/(x + (2-a)/(1 + 2/(x + ⋯)))))` (DLMF 8.9.2), for real
`a` and `x`. -/
@[expose]
def legendreGammaContinuedFraction (α x : ℝ) : GenContFract ℝ :=
  positiveContFract (numerator α x) (denominator x)

open LegendreGammaContinuedFraction in
/-- The defining partial numerators and denominators of Legendre's continued fraction. -/
theorem legendreGammaContinuedFraction_def (α x : ℝ) :
    legendreGammaContinuedFraction α x = positiveContFract (numerator α x) (denominator x) :=
  rfl

open LegendreGammaContinuedFraction in
/-- **The continued fraction for `Γ(a,x)`** (DLMF 8.9.2, Temme (11.19)): for real `a < 1` and
`x > 0`, the convergents of
`x^a e^{-x}/(x + (1-a)/(1 + 1/(x + (2-a)/(1 + 2/(x + ⋯)))))` converge to `Γ(a,x)`. This is the
special case of DLMF 8.9.2 with real `a < 1` and `z = x > 0`, where all elements are positive;
the DLMF form for complex `a` and `|ph z| < π` is
`DLMF.Confluent.upperIncompleteGamma_continuedFraction_complex`. -/
@[dlmf 8.9.E2 "special case: real a < 1 and z = x > 0"]
theorem tendsto_convs_legendreGammaContinuedFraction {α x : ℝ} (hα : α < 1) (hx : 0 < x) :
    Tendsto (legendreGammaContinuedFraction α x).convs atTop
        (𝓝 (DLMF.Confluent.upperIncompleteGamma α x).re) := by
  have h := tendsto_convs_positiveContFract (numerator_pos hα hx) (denominator_pos hx)
    (tail_pos (α := α) hx) (tail_recurrence hx) (tendsto_seidelSternSum hα hx)
  have hval : numerator α x 0 * tail α x 1 / tail α x 0 =
      (DLMF.Confluent.upperIncompleteGamma α x).re := by
    rw [upperIncompleteGamma_eq_gammaTail α hx, ofReal_re]
    have h1 := tail_two_mul_add_one α x 0
    simp only [mul_zero, zero_add] at h1
    rw [h1]
    simp [numerator, tail]
  rw [← hval]
  exact h


end DLMF.Statistical

end
