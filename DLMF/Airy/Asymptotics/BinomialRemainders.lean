/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Asymptotics.LaplaceSectors
public import DLMF.Airy.Bessel
public import DLMF.Airy.StieltjesForm
public import DLMF.Gamma.IntegralRepresentations.DigammaAndBinet
import DLMF.Airy.Relations.InverseBesselRelations
import DLMF.Airy.Relations.BesselRepresentations
import DLMF.Confluent.IntegralRepresentations.EulerAndBessel
import DLMF.Confluent.BasicProperties.Continuity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.Analytic.Binomial
import DLMF.Airy.Basic.Properties

/-!
# Binomial remainders and real Airy remainders

Binomial remainders and real Laplace representations give signed first-neglected-term bounds
for the expansions of `Ai` and `Ai'` on the positive axis (DLMF §9.7(iii)).

## Main definitions

* `RealRemainders.rho`: the remainder of the binomial series of `(1 + t)^β`.

## Main results

* `RealRemainders.rho_between`, `RealRemainders.integral_between`: the binomial remainder and its
  Laplace transform lie between `0` and the first neglected term.
* `airyAi_real_error`, `airyAiDeriv_real_error`: first-neglected-term remainder bounds and
  signs for `Ai` and `Ai'` (DLMF §9.7(iii)).
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF.Confluent

open scoped Real Topology Interval

namespace DLMF.Airy

/-! ### Real-axis error bounds (DLMF §9.7(iii), 9.7.15)

On the positive axis the normalized `Ai` and `Ai'` are Laplace integrals
`(2ζ)^a Γ(a)⁻¹ ∫₀^∞ e^{-2ζr} r^{a-1} (1+r)^β dr` with `(a, β) = (5/6, -1/6)`, `(7/6, 1/6)`.
The binomial remainder of `(1+r)^β` after `N ≥ β` terms lies between `0` and the first
neglected term, which gives the classical enveloping property of the expansions.
-/

/-! ### Binomial remainders -/

/-- The remainder of the binomial series of `(1 + t)^β` after `N` terms. -/
@[expose]
def RealRemainders.rho (β : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  (1 + t) ^ β - ∑ n ∈ Finset.range N, Ring.choose β n * t ^ n

/-- The defining equation of `rho`. -/
theorem RealRemainders.rho_def (β : ℝ) (N : ℕ) (t : ℝ) :
    RealRemainders.rho β N t = (1 + t) ^ β - ∑ n ∈ Finset.range N, Ring.choose β n * t ^ n := rfl

/-- `(m + 1) binom(β, m + 1) = β binom(β - 1, m)`. -/
theorem RealRemainders.choose_succ (β : ℝ) (m : ℕ) :
    ((m : ℝ) + 1) * Ring.choose β (m + 1) = β * Ring.choose (β - 1) m := by
  have h := Ring.choose_smul_choose β (n := m + 1) (k := 1) (by omega)
  simp only [Nat.choose_one_right, Ring.choose_one_right, Nat.cast_one, Nat.add_sub_cancel,
    nsmul_eq_mul] at h
  rw [← h]; push_cast; ring

/-- The derivative of the binomial remainder `ρ_{β,N+1}` is `β ρ_{β-1,N}` on `t > -1`. -/
theorem RealRemainders.hasDerivAt_rho (β : ℝ) (N : ℕ) {t : ℝ} (ht : -1 < t) :
    HasDerivAt (RealRemainders.rho β (N + 1)) (β * RealRemainders.rho (β - 1) N t) t := by
  have hfun : RealRemainders.rho β (N + 1) = fun t => (1 + t) ^ β -
      (∑ m ∈ Finset.range N, Ring.choose β (m + 1) * t ^ (m + 1) + Ring.choose β 0) := by
    funext t; rw [RealRemainders.rho, Finset.sum_range_succ', pow_zero, mul_one]
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ => (1 + t) ^ β) (1 * β * (1 + t) ^ (β - 1)) t :=
    ((hasDerivAt_id t).const_add 1).rpow_const (Or.inl (by simp; linarith))
  have h2 : HasDerivAt (fun t : ℝ => ∑ m ∈ Finset.range N, Ring.choose β (m + 1) * t ^ (m + 1))
      (∑ m ∈ Finset.range N, Ring.choose β (m + 1) * (((m + 1 : ℕ) : ℝ) * t ^ m)) t := by
    have := HasDerivAt.fun_sum (u := Finset.range N)
      (A := fun m (t : ℝ) => Ring.choose β (m + 1) * t ^ (m + 1))
      (A' := fun m => Ring.choose β (m + 1) * (((m + 1 : ℕ) : ℝ) * t ^ m)) (x := t)
      (fun m _ => by
        have := (hasDerivAt_pow (m + 1) t).const_mul (Ring.choose β (m + 1))
        simpa using this)
    simpa using this
  refine (h1.fun_sub (h2.add_const _)).congr_deriv ?_
  rw [RealRemainders.rho, mul_sub, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun m _ => ?_
    have := RealRemainders.choose_succ β m
    push_cast
    linear_combination t ^ m * this

/-- A function vanishing at `0` with nonnegative derivative on `[0, ∞)` is nonnegative there. -/
theorem RealRemainders.nonneg_of_deriv {φ g : ℝ → ℝ} (hφ : ∀ t, 0 ≤ t → HasDerivAt φ (g t) t)
    (h0 : φ 0 = 0) (hg : ∀ t, 0 ≤ t → 0 ≤ g t) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ φ t := by
  have hmono : MonotoneOn φ (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx => (hφ x hx).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Ici] at hx
        exact (hφ x (le_of_lt hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hφ x (le_of_lt hx)).deriv]
    exact hg x (le_of_lt hx)
  have := hmono (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr ht) ht
  rwa [h0] at this

/-- **Binomial remainder bound**: for `β ≤ N` and `t ≥ 0` the remainder lies between `0` and
the first neglected term `binom(β, N) t^N`. -/
theorem RealRemainders.rho_between (N : ℕ) : ∀ β : ℝ, β ≤ N → ∀ t : ℝ, 0 ≤ t →
    0 ≤ RealRemainders.rho β N t * (Ring.choose β N * t ^ N - RealRemainders.rho β N t) := by
  induction N with
  | zero =>
    intro β hβ t ht
    simp only [RealRemainders.rho, Finset.range_zero, Finset.sum_empty, sub_zero,
        Ring.choose_zero_right,
      pow_zero, one_mul]
    have h1 : 0 ≤ (1 + t) ^ β := Real.rpow_nonneg (by linarith) _
    have h2 : (1 + t) ^ β ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by simpa using hβ)
    nlinarith
  | succ N ih =>
    intro β hβ t ht
    have hih : ∀ s, 0 ≤ s → 0 ≤ (β * RealRemainders.rho (β - 1) N s) *
        (β * Ring.choose (β - 1) N * s ^ N - β * RealRemainders.rho (β - 1) N s) := by
      intro s hs
      have := ih (β - 1) (by push_cast at hβ; linarith) s hs
      nlinarith [sq_nonneg β]
    have hd : ∀ s, 0 ≤ s →
        HasDerivAt (RealRemainders.rho β (N + 1)) (β * RealRemainders.rho (β - 1) N s) s :=
      fun s hs => RealRemainders.hasDerivAt_rho β N (by linarith)
    have hB : ∀ s : ℝ, HasDerivAt (fun s => Ring.choose β (N + 1) * s ^ (N + 1))
        (β * Ring.choose (β - 1) N * s ^ N) s := fun s => by
      have := (hasDerivAt_pow (N + 1) s).const_mul (Ring.choose β (N + 1))
      refine this.congr_deriv ?_
      have := RealRemainders.choose_succ β N
      push_cast
      linear_combination s ^ N * this
    have h00 : RealRemainders.rho β (N + 1) 0 = 0 := by
      simp [RealRemainders.rho, Finset.sum_range_succ']
    set c := Ring.choose β (N + 1)
    rcases le_total 0 c with hc | hc
    · have hcN : ∀ s, 0 ≤ s → 0 ≤ β * Ring.choose (β - 1) N * s ^ N := fun s hs => by
        rw [← RealRemainders.choose_succ]; positivity
      have hg : ∀ s, 0 ≤ s → 0 ≤ β * RealRemainders.rho (β - 1) N s ∧
          β * RealRemainders.rho (β - 1) N s ≤ β * Ring.choose (β - 1) N * s ^ N := fun s hs => by
        have h1 := hih s hs; have h2 := hcN s hs
        constructor <;> nlinarith
      have p1 := RealRemainders.nonneg_of_deriv hd h00 (fun s hs => (hg s hs).1) ht
      have p2 := RealRemainders.nonneg_of_deriv
          (φ := fun s => c * s ^ (N + 1) - RealRemainders.rho β (N + 1) s)
        (fun s hs => (hB s).sub (hd s hs)) (by simp [h00]) (fun s hs => by
          have := (hg s hs).2; linarith) ht
      exact mul_nonneg p1 p2
    · have hcN : ∀ s, 0 ≤ s → β * Ring.choose (β - 1) N * s ^ N ≤ 0 := fun s hs => by
        rw [← RealRemainders.choose_succ, mul_assoc]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (mul_nonpos_of_nonpos_of_nonneg hc (by positivity))
      have hg : ∀ s, 0 ≤ s → β * RealRemainders.rho (β - 1) N s ≤ 0 ∧
          β * Ring.choose (β - 1) N * s ^ N ≤ β * RealRemainders.rho (β - 1) N s := fun s hs => by
        have h1 := hih s hs; have h2 := hcN s hs
        constructor <;> nlinarith
      have p1 := RealRemainders.nonneg_of_deriv (φ := fun s => -RealRemainders.rho β (N + 1) s)
        (fun s hs => (hd s hs).neg) (by simp [h00]) (fun s hs => by
          have := (hg s hs).1; linarith) ht
      have p2 := RealRemainders.nonneg_of_deriv
          (φ := fun s => RealRemainders.rho β (N + 1) s - c * s ^ (N + 1))
        (fun s hs => (hd s hs).sub (hB s)) (by simp [h00]) (fun s hs => by
          have := (hg s hs).2; linarith) ht
      have := mul_nonneg p1 p2
      linarith

/-- The moments `∫₀^∞ e^{-sr} r^{a-1} r^n dr = Γ(a+n) s^{-(a+n)}`. -/
theorem RealRemainders.moment {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (n : ℕ) :
    IntegrableOn (fun r : ℝ => Real.exp (-(s * r)) * r ^ (a - 1) * r ^ n) (Ioi 0) ∧
    ∫ r in Ioi (0 : ℝ), Real.exp (-(s * r)) * r ^ (a - 1) * r ^ n =
      Real.Gamma (a + n) * s ^ (-(a + n)) := by
  have heq : EqOn (fun r : ℝ => Real.exp (-(s * r)) * r ^ (a - 1) * r ^ n)
      (fun r : ℝ => r ^ (a - 1 + n) * Real.exp (-s * r ^ (1 : ℝ))) (Ioi 0) := by
    intro r hr
    simp only [Real.rpow_one]
    rw [Real.rpow_add hr, Real.rpow_natCast]; ring_nf
  have hq : -1 < a - 1 + n := by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith
  refine ⟨(integrableOn_rpow_mul_exp_neg_mul_rpow hq one_pos hs).congr_fun heq.symm
    measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    _root_.integral_rpow_mul_exp_neg_mul_rpow one_pos hq hs]
  rw [show (a - 1 + n + 1) / 1 = a + n by ring, show -(a - 1 + n + 1) / 1 = -(a + n) by ring]
  ring

/-- If `p` lies between `0` and `q` (`p (q - p) ≥ 0`) then `|p| ≤ |q|`. -/
theorem RealRemainders.sq_le_of_between {p q : ℝ} (h : 0 ≤ p * (q - p)) : |p| ≤ |q| :=
  sq_le_sq.mp (by nlinarith [sq_nonneg (q - p)])

/-- **Integrated binomial remainder**: the Laplace transform of the remainder lies between `0`
and that of the first neglected term. -/
theorem RealRemainders.integral_between {a s β : ℝ} (ha : 0 < a) (hs : 0 < s) {N : ℕ} (hβ : β ≤ N) :
    IntegrableOn (fun r : ℝ => Real.exp (-(s * r)) * r ^ (a - 1) *
        RealRemainders.rho β N r) (Ioi 0) ∧
    0 ≤ (∫ r in Ioi (0 : ℝ), Real.exp (-(s * r)) * r ^ (a - 1) * RealRemainders.rho β N r) *
      (Ring.choose β N * (Real.Gamma (a + N) * s ^ (-(a + N))) -
        ∫ r in Ioi (0 : ℝ), Real.exp (-(s * r)) * r ^ (a - 1) * RealRemainders.rho β N r) := by
  obtain ⟨hmi, hmv⟩ := RealRemainders.moment ha hs N
  set c := Ring.choose β N
  have hw : ∀ r : ℝ, 0 < r → 0 ≤ Real.exp (-(s * r)) * r ^ (a - 1) := fun r hr =>
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hr.le _)
  have hb : ∀ r : ℝ, 0 < r → 0 ≤ RealRemainders.rho β N r *
      (c * r ^ N - RealRemainders.rho β N r) :=
    fun r hr => RealRemainders.rho_between N β hβ r hr.le
  have hmeas : AEStronglyMeasurable
      (fun r : ℝ => Real.exp (-(s * r)) * r ^ (a - 1) * RealRemainders.rho β N r)
      (volume.restrict (Ioi 0)) := by
    refine Measurable.aestronglyMeasurable ?_
    unfold RealRemainders.rho
    fun_prop
  have hint : IntegrableOn
      (fun r : ℝ => Real.exp (-(s * r)) * r ^ (a - 1) * RealRemainders.rho β N r)
      (Ioi 0) := by
    refine Integrable.mono' (hmi.const_mul |c|) hmeas ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr => ?_)
    have h1 := RealRemainders.sq_le_of_between (hb r hr)
    have h2 := hw r hr
    rw [abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt (mem_Ioi.mp hr)) N)] at h1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h2]
    calc Real.exp (-(s * r)) * r ^ (a - 1) * |RealRemainders.rho β N r|
        ≤ Real.exp (-(s * r)) * r ^ (a - 1) * (|c| * r ^ N) := by
          gcongr
      _ = |c| * (Real.exp (-(s * r)) * r ^ (a - 1) * r ^ N) := by ring
  refine ⟨hint, ?_⟩
  have hM : ∫ r in Ioi (0 : ℝ), Real.exp (-(s * r)) * r ^ (a - 1) * (c * r ^ N) =
      c * (Real.Gamma (a + N) * s ^ (-(a + N))) := by
    rw [← hmv, ← integral_const_mul]
    congr 1; funext r; ring
  rw [← hM]
  have hMi : IntegrableOn (fun r : ℝ => Real.exp (-(s * r)) * r ^ (a - 1) * (c * r ^ N)) (Ioi 0) :=
    IntegrableOn.congr_fun (hmi.const_mul c) (fun r _ => by ring) measurableSet_Ioi
  rcases le_total 0 c with hc | hc
  · have hlo : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ Real.exp (-(s * r)) * r ^ (a - 1) *
        RealRemainders.rho β N r :=
      fun r hr => by
        have := hb r hr; have := hw r hr
        have hcr : 0 ≤ c * r ^ N := mul_nonneg hc (pow_nonneg (le_of_lt (mem_Ioi.mp hr)) N)
        have : 0 ≤ RealRemainders.rho β N r := by nlinarith
        positivity
    have hhi : ∀ r ∈ Ioi (0 : ℝ), Real.exp (-(s * r)) * r ^ (a - 1) * RealRemainders.rho β N r ≤
        Real.exp (-(s * r)) * r ^ (a - 1) * (c * r ^ N) := fun r hr => by
      have := hb r hr; have h2 := hw r hr
      have hcr : 0 ≤ c * r ^ N := mul_nonneg hc (pow_nonneg (le_of_lt (mem_Ioi.mp hr)) N)
      have : RealRemainders.rho β N r ≤ c * r ^ N := by nlinarith
      exact mul_le_mul_of_nonneg_left this h2
    have h1 := setIntegral_nonneg (μ := volume) measurableSet_Ioi hlo
    have h2 := setIntegral_mono_on hint hMi measurableSet_Ioi hhi
    exact mul_nonneg h1 (by linarith)
  · have hlo : ∀ r ∈ Ioi (0 : ℝ), Real.exp (-(s * r)) * r ^ (a - 1) *
        RealRemainders.rho β N r ≤ 0 :=
      fun r hr => by
        have := hb r hr; have h2 := hw r hr
        have hcr : c * r ^ N ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hc (pow_nonneg (le_of_lt (mem_Ioi.mp hr)) N)
        have : RealRemainders.rho β N r ≤ 0 := by nlinarith
        exact mul_nonpos_of_nonneg_of_nonpos h2 this
    have hhi : ∀ r ∈ Ioi (0 : ℝ), Real.exp (-(s * r)) * r ^ (a - 1) * (c * r ^ N) ≤
        Real.exp (-(s * r)) * r ^ (a - 1) * RealRemainders.rho β N r := fun r hr => by
      have := hb r hr; have h2 := hw r hr
      have hcr : c * r ^ N ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hc (pow_nonneg (le_of_lt (mem_Ioi.mp hr)) N)
      have : c * r ^ N ≤ RealRemainders.rho β N r := by nlinarith
      exact mul_le_mul_of_nonneg_left this h2
    have h1 := setIntegral_nonpos (μ := volume) measurableSet_Ioi hlo
    have h2 := setIntegral_mono_on hMi hint measurableSet_Ioi hhi
    exact mul_nonneg_of_nonpos_of_nonpos h1 (by linarith)

/-- The Laplace integral of the full kernel splits into the remainder and the moments. -/
theorem RealRemainders.split {a s β : ℝ} (ha : 0 < a) (hs : 0 < s) (N : ℕ) (hβ : β ≤ N) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-(s * r)) * (r ^ (a - 1) * (1 + r) ^ β) =
      (∫ r in Ioi (0 : ℝ), Real.exp (-(s * r)) * r ^ (a - 1) * RealRemainders.rho β N r) +
      ∑ n ∈ Finset.range N, Ring.choose β n * (Real.Gamma (a + n) * s ^ (-(a + n))) := by
  have hint := (RealRemainders.integral_between ha hs hβ).1
  have heq : ∀ r : ℝ, Real.exp (-(s * r)) * (r ^ (a - 1) * (1 + r) ^ β) =
      Real.exp (-(s * r)) * r ^ (a - 1) * RealRemainders.rho β N r +
        ∑ n ∈ Finset.range N, Ring.choose β n * (Real.exp (-(s * r)) * r ^ (a - 1) * r ^ n) := by
    intro r
    simp only [RealRemainders.rho]
    rw [mul_sub, Finset.mul_sum]
    have : ∀ n ∈ Finset.range N, Real.exp (-(s * r)) * r ^ (a - 1) * (Ring.choose β n * r ^ n) =
        Ring.choose β n * (Real.exp (-(s * r)) * r ^ (a - 1) * r ^ n) := fun n _ => by ring
    rw [Finset.sum_congr rfl this]
    ring
  simp_rw [heq]
  rw [integral_add hint, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul, (RealRemainders.moment ha hs n).2]
  · intro n _
    exact ((RealRemainders.moment ha hs n).1.const_mul (Ring.choose β n))
  · exact integrable_finsetSum _ fun n _ => (RealRemainders.moment ha hs n).1.const_mul _

/-- One term of the expansion as a real number. -/
theorem RealRemainders.term {a s β : ℝ} (ha : 0 < a) (hs : 0 < s) (n : ℕ) (Z : ℂ) (hZ : 2 * Z = s) :
    1 / Gamma ((a : ℝ) : ℂ) * (Gamma ((n : ℂ) + ((a : ℝ) : ℂ)) * Ring.choose ((β : ℝ) : ℂ) n) /
      2 ^ n / Z ^ n =
    ((s ^ a / Real.Gamma a * (Ring.choose β n * (Real.Gamma (a + n) * s ^ (-(a + n)))) : ℝ) :
      ℂ) := by
  have hZ' : Z = ((s / 2 : ℝ) : ℂ) := by push_cast; linear_combination hZ / 2
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hs0 : s ≠ 0 := hs.ne'
  rw [hZ', show (n : ℂ) + ((a : ℝ) : ℂ) = ((n + a : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofRealHom_eq_coe β,
    ← Ring.map_choose, Complex.ofRealHom_eq_coe]
  have hpow : s ^ a * s ^ (-(a + n)) = (s ^ n)⁻¹ := by
    rw [← Real.rpow_add hs, show a + -(a + n) = -(n : ℝ) by ring, Real.rpow_neg hs.le,
      Real.rpow_natCast]
  rw [show (1 : ℂ) / (Real.Gamma a : ℂ) * (((Real.Gamma (n + a) : ℝ) : ℂ) *
      ((Ring.choose β n : ℝ) : ℂ)) / 2 ^ n / ((s / 2 : ℝ) : ℂ) ^ n =
      ((1 / Real.Gamma a * (Real.Gamma (n + a) * Ring.choose β n) / 2 ^ n / (s / 2) ^ n : ℝ) : ℂ)
      by push_cast; ring]
  congr 1
  rw [show s ^ a / Real.Gamma a * (Ring.choose β n * (Real.Gamma (a + n) * s ^ (-(a + n)))) =
      Ring.choose β n * Real.Gamma (a + n) * (s ^ a * s ^ (-(a + n))) / Real.Gamma a by ring,
    hpow, add_comm (n : ℝ) a, div_pow]
  field_simp

/-- The exact normalized remainder as a real Laplace integral of the binomial remainder. -/
theorem RealRemainders.remainder {a s β : ℝ} (ha : 0 < a) (hs : 0 < s) (N : ℕ) (hβ : β ≤ N) (Z : ℂ)
    (hZ : 2 * Z = s) :
    (((s ^ a / Real.Gamma a *
        ∫ r in Ioi (0 : ℝ), Real.exp (-(s * r)) * (r ^ (a - 1) * (1 + r) ^ β) : ℝ)) : ℂ) -
      ∑ n ∈ Finset.range N, 1 / Gamma ((a : ℝ) : ℂ) *
        (Gamma ((n : ℂ) + ((a : ℝ) : ℂ)) * Ring.choose ((β : ℝ) : ℂ) n) / 2 ^ n / Z ^ n =
    ((s ^ a / Real.Gamma a *
      ∫ r in Ioi (0 : ℝ), Real.exp (-(s * r)) * r ^ (a - 1) *
          RealRemainders.rho β N r : ℝ) : ℂ) := by
  rw [RealRemainders.split ha hs N hβ, mul_add, ofReal_add, add_sub_assoc, add_eq_left, sub_eq_zero,
    Finset.mul_sum, ofReal_sum]
  exact Finset.sum_congr rfl fun n _ => (RealRemainders.term ha hs n Z hZ).symm

/-! ### The real axis -/

/-- For `x > 0`, `ζ(x)` is the real number `(2/3) x^{3/2}`. -/
theorem RealRemainders.zeta_ofReal {x : ℝ} (hx : 0 < x) :
    airyZetaComplex (x : ℂ) = ((airyZeta x : ℝ) : ℂ) := by
  rw [airyZetaComplex, airyZeta, show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow hx.le]
  push_cast; ring

/-- For `x > 0`, `log 2 + ζ̃(x) = log (2 ζ(x))` (real logarithm). -/
theorem RealRemainders.log_two_add {x : ℝ} (hx : 0 < x) :
    log 2 + airyLogZeta x = ((Real.log (2 * airyZeta x) : ℝ) : ℂ) := by
  have h2 : log (2 : ℂ) = ((Real.log 2 : ℝ) : ℂ) := by
    rw [ofReal_log (by norm_num)]; norm_num
  have h23 : log (2 / 3 : ℂ) = ((Real.log (2 / 3) : ℝ) : ℂ) := by
    rw [ofReal_log (by norm_num)]; push_cast; ring_nf
  have hxl : log (x : ℂ) = ((Real.log x : ℝ) : ℂ) := (ofReal_log hx.le).symm
  rw [airyLogZeta, h2, h23, hxl, airyZeta, Real.log_mul (by norm_num) (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_rpow hx]
  push_cast; ring

/-- For `x > 0`, `exp (a (log 2 + ζ̃(x))) = (2 ζ(x))^a`. -/
theorem RealRemainders.exp_mul {x : ℝ} (hx : 0 < x) (a : ℝ) :
    exp ((a : ℂ) * (log 2 + airyLogZeta x)) = (((2 * airyZeta x) ^ a : ℝ) : ℂ) := by
  have hs : 0 < 2 * airyZeta x := by have := airyZeta_pos hx; linarith
  rw [RealRemainders.log_two_add hx, ← ofReal_mul, ← ofReal_exp, Real.rpow_def_of_pos hs, mul_comm]

/-- For `x > 0` the Laplace integral of the kernel `t^{a-1}(1+t)^β` is real. -/
theorem RealRemainders.integral_ofReal {x : ℝ} (hx : 0 < x) (a β : ℝ) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-(2 * airyZetaComplex x * t)) *
        RotatedExpansions.kernel a β t =
      ((∫ r in Ioi (0 : ℝ), Real.exp (-(2 * airyZeta x * r)) * (r ^ (a - 1) * (1 + r) ^ β) : ℝ)
        : ℂ) := by
  rw [← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : 0 ≤ r := le_of_lt hr
  simp only [RotatedExpansions.kernel, RealRemainders.zeta_ofReal hx]
  rw [ofReal_mul, ofReal_mul, ofReal_exp, ofReal_cpow hr0, ofReal_cpow (by linarith : 0 ≤ 1 + r)]
  push_cast; ring_nf

/-- The real Laplace representation of the normalized `Ai` on the positive axis. -/
theorem RealRemainders.ai_representation {x : ℝ} (hx : 0 < x) :
    airyAi x / airyPrefactor .ai x =
      ((((2 * airyZeta x) ^ (5 / 6 : ℝ) / Real.Gamma (5 / 6) *
        ∫ r in Ioi (0 : ℝ), Real.exp (-(2 * airyZeta x * r)) *
          (r ^ ((5 / 6 : ℝ) - 1) * (1 + r) ^ (-1 / 6 : ℝ))) : ℝ) : ℂ) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have harg : |arg (x : ℂ)| < π / 3 := by
    rw [arg_ofReal_of_nonneg hx.le, abs_zero]; positivity
  have hG : Gamma ((5 / 6 : ℝ) : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp)
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hq : (x : ℂ) ^ (1 / 4 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hx0)
  have hE : exp (airyZetaComplex x) * exp (-airyZetaComplex x) = 1 := by
    rw [← exp_add]; simp
  have hc := RotatedExpansions.exp_combine hx0 (-1 / 6) (2 / 3) (1 / 4) (5 / 6) (by ring)
  have hc' : 2 * (3 : ℂ) ^ (-1 / 6 : ℂ) * exp (2 / 3 * airyLogZeta x) * (x : ℂ) ^ (1 / 4 : ℂ) =
      exp (((5 / 6 : ℝ) : ℂ) * (log 2 + airyLogZeta x)) := by
    have h1 : exp (-((5 / 6 : ℂ) * (log 2 + airyLogZeta x))) *
        exp ((5 / 6 : ℂ) * (log 2 + airyLogZeta x)) = 1 := by rw [← exp_add]; simp
    push_cast
    linear_combination exp ((5 / 6 : ℂ) * (log 2 + airyLogZeta x)) * hc -
      (2 * (3 : ℂ) ^ (-1 / 6 : ℂ) * exp (2 / 3 * airyLogZeta x) * (x : ℂ) ^ (1 / 4 : ℂ)) * h1
  rw [RotatedExpansions.airyAi_anchor hx0 harg, RealRemainders.integral_ofReal hx, ofReal_mul,
    ofReal_div ((2 * airyZeta x) ^ (5 / 6 : ℝ)) (Real.Gamma (5 / 6)),
    ← RealRemainders.exp_mul hx, ← hc', ← Complex.Gamma_ofReal]
  simp only [airyPrefactor]
  rw [exp_sub]
  generalize ((∫ r in Ioi (0 : ℝ), Real.exp (-(2 * airyZeta x * r)) *
    (r ^ ((5 / 6 : ℝ) - 1) * (1 + r) ^ (-1 / 6 : ℝ)) : ℝ) : ℂ) = K
  field_simp
  linear_combination (-K) * hE

/-- The real Laplace representation of the normalized `Ai'` on the positive axis. -/
theorem RealRemainders.aiDeriv_representation {x : ℝ} (hx : 0 < x) :
    airyAiDeriv x / airyPrefactor .aiDeriv x =
      ((((2 * airyZeta x) ^ (7 / 6 : ℝ) / Real.Gamma (7 / 6) *
        ∫ r in Ioi (0 : ℝ), Real.exp (-(2 * airyZeta x * r)) *
          (r ^ ((7 / 6 : ℝ) - 1) * (1 + r) ^ (1 / 6 : ℝ))) : ℝ) : ℂ) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have harg : |arg (x : ℂ)| < π / 3 := by
    rw [arg_ofReal_of_nonneg hx.le, abs_zero]; positivity
  have hG : Gamma ((7 / 6 : ℝ) : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp)
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hq : (x : ℂ) ^ (1 / 4 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hx0)
  have hqq : (x : ℂ) ^ (-1 / 4 : ℂ) * (x : ℂ) ^ (1 / 4 : ℂ) = 1 := by
    rw [← cpow_add _ _ hx0]; norm_num
  have hE : exp (airyZetaComplex x) * exp (-airyZetaComplex x) = 1 := by
    rw [← exp_add]; simp
  have hc := RotatedExpansions.exp_combine hx0 (1 / 6) (4 / 3) (-1 / 4) (7 / 6) (by ring)
  have hc' : 2 * (3 : ℂ) ^ (1 / 6 : ℂ) * exp (4 / 3 * airyLogZeta x) * (x : ℂ) ^ (-1 / 4 : ℂ) =
      exp (((7 / 6 : ℝ) : ℂ) * (log 2 + airyLogZeta x)) := by
    have h1 : exp (-((7 / 6 : ℂ) * (log 2 + airyLogZeta x))) *
        exp ((7 / 6 : ℂ) * (log 2 + airyLogZeta x)) = 1 := by rw [← exp_add]; simp
    push_cast
    linear_combination exp ((7 / 6 : ℂ) * (log 2 + airyLogZeta x)) * hc -
      (2 * (3 : ℂ) ^ (1 / 6 : ℂ) * exp (4 / 3 * airyLogZeta x) * (x : ℂ) ^ (-1 / 4 : ℂ)) * h1
  rw [RotatedExpansions.airyAiDeriv_anchor hx0 harg, RealRemainders.integral_ofReal hx, ofReal_mul,
    ofReal_div ((2 * airyZeta x) ^ (7 / 6 : ℝ)) (Real.Gamma (7 / 6)),
    ← RealRemainders.exp_mul hx, ← hc', ← Complex.Gamma_ofReal]
  simp only [airyPrefactor]
  rw [exp_sub]
  generalize ((∫ r in Ioi (0 : ℝ), Real.exp (-(2 * airyZeta x * r)) *
    (r ^ ((7 / 6 : ℝ) - 1) * (1 + r) ^ (1 / 6 : ℝ)) : ℝ) : ℂ) = K
  field_simp
  have hqq' : (x : ℂ) ^ (-(1 / 4) : ℂ) * (x : ℂ) ^ (1 / 4 : ℂ) = 1 := by
    rw [← cpow_add _ _ hx0]; norm_num
  linear_combination (-K * (x : ℂ) ^ (1 / 4 : ℂ) * (x : ℂ) ^ (-(1 / 4) : ℂ)) * hE + (-K) * hqq'

/-- Packaged form: remainder and first neglected term on the positive axis. -/
theorem RealRemainders.pack {a β : ℝ} (ha : 0 < a) {N : ℕ} (hβ : β ≤ N) {x : ℝ} (hx : 0 < x)
    {f : ℂ → ℂ} (hf : f x = ((((2 * airyZeta x) ^ a / Real.Gamma a *
        ∫ r in Ioi (0 : ℝ), Real.exp (-(2 * airyZeta x * r)) * (r ^ (a - 1) * (1 + r) ^ β)) : ℝ)
          : ℂ))
    {c : ℕ → ℂ} (hc : ∀ n : ℕ, 1 / Gamma ((a : ℝ) : ℂ) *
      (Gamma ((n : ℂ) + ((a : ℝ) : ℂ)) * Ring.choose ((β : ℝ) : ℂ) n) / 2 ^ n = c n) :
    ‖f x - ∑ k ∈ Finset.range N, c k / airyZetaComplex x ^ k‖ ≤ ‖c N / airyZetaComplex x ^ N‖ ∧
      0 ≤ (f x - ∑ k ∈ Finset.range N, c k / airyZetaComplex x ^ k).re * (c N).re := by
  have hs : 0 < 2 * airyZeta x := by have := airyZeta_pos hx; linarith
  have hZ : 2 * airyZetaComplex x = ((2 * airyZeta x : ℝ) : ℂ) := by
    rw [RealRemainders.zeta_ofReal hx]; push_cast; ring
  set s := 2 * airyZeta x
  have hR := RealRemainders.remainder ha hs N hβ _ hZ
  simp only [hc] at hR
  have hT := RealRemainders.term (β := β) ha hs N _ hZ
  rw [hc] at hT
  rw [hf, hR, hT]
  obtain ⟨-, hb⟩ := RealRemainders.integral_between (β := β) ha hs hβ
  set J := ∫ r in Ioi (0 : ℝ), Real.exp (-(s * r)) * r ^ (a - 1) * RealRemainders.rho β N r
  set M := Ring.choose β N * (Real.Gamma (a + N) * s ^ (-(a + N)))
  have hC : 0 < s ^ a / Real.Gamma a :=
      div_pos (Real.rpow_pos_of_pos hs _) (Real.Gamma_pos_of_pos ha)
  set C := s ^ a / Real.Gamma a
  have hb' : 0 ≤ (C * J) * (C * M - C * J) := by
    have : (C * J) * (C * M - C * J) = C ^ 2 * (J * (M - J)) := by ring
    rw [this]; positivity
  refine ⟨?_, ?_⟩
  · rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact RealRemainders.sq_le_of_between hb'
  · have hcN : c N = ((C * M * airyZeta x ^ N : ℝ) : ℂ) := by
      have hz0 : airyZetaComplex x ^ N ≠ 0 := by
        rw [RealRemainders.zeta_ofReal hx];
            exact pow_ne_zero _ (ofReal_ne_zero.mpr (airyZeta_pos hx).ne')
      have : c N = c N / airyZetaComplex x ^ N * airyZetaComplex x ^ N := by field_simp
      rw [this, hT, RealRemainders.zeta_ofReal hx]; push_cast; ring
    rw [hcN, ofReal_re, ofReal_re]
    have hz := pow_pos (airyZeta_pos hx) N
    have : C * J * (C * M * airyZeta x ^ N) = (C * J * (C * M - C * J) + (C * J) ^ 2) *
      airyZeta x ^ N := by ring
    rw [this]; positivity

/-- `‖e^{-ζ}/(2√π x^{1/4})‖ = e^{-ζ(x)}/(2√π x^{1/4})` for `x > 0`. -/
theorem RealRemainders.norm_prefactor_ai {x : ℝ} (hx : 0 < x) :
    ‖airyPrefactor .ai x‖ = Real.exp (-airyZeta x) / (2 * Real.sqrt π * x ^ (1 / 4 : ℝ)) := by
  have hq : ‖(x : ℂ) ^ (1 / 4 : ℂ)‖ = x ^ (1 / 4 : ℝ) := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hx.le,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [airyPrefactor, norm_div, norm_mul, norm_mul, hq, Complex.norm_exp, neg_re,
    RealRemainders.zeta_ofReal hx, ofReal_re, Complex.norm_real, Complex.norm_two,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- `‖-x^{1/4} e^{-ζ}/(2√π)‖ = x^{1/4} e^{-ζ(x)}/(2√π)` for `x > 0`. -/
theorem RealRemainders.norm_prefactor_aiDeriv {x : ℝ} (hx : 0 < x) :
    ‖airyPrefactor .aiDeriv x‖ = x ^ (1 / 4 : ℝ) * Real.exp (-airyZeta x) / (2 * Real.sqrt π) := by
  have hq : ‖(x : ℂ) ^ (1 / 4 : ℂ)‖ = x ^ (1 / 4 : ℝ) := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hx.le,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [airyPrefactor, norm_div, norm_mul, norm_neg, norm_mul, hq, Complex.norm_exp, neg_re,
    RealRemainders.zeta_ofReal hx, ofReal_re, Complex.norm_real, Complex.norm_two,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- `u_0 = 1`. -/
theorem RealRemainders.airyU_zero : airyU 0 = 1 := by simp [airyU]
/-- `u_1 = 5/72`. -/
theorem RealRemainders.airyU_one : airyU 1 = 5 / 72 := by
  simp [airyU, ascPochhammer_one]; norm_num
/-- `v_0 = 1`. -/
theorem RealRemainders.airyV_zero : airyV 0 = 1 := by simp [airyV, RealRemainders.airyU_zero]
/-- `v_1 = -7/72`. -/
theorem RealRemainders.airyV_one : airyV 1 = -7 / 72 := by
  rw [airyV, RealRemainders.airyU_one]; norm_num

/-- First-neglected-term remainder bound and its sign, DLMF §9.7(iii). -/
theorem airyAi_real_error {x : ℝ} (hx : 0 < x) {N : ℕ} :
    ‖airyRemainder .ai N x‖ ≤
      ‖airyExpansionCoeff .ai N / airyZetaComplex x ^ N‖ ∧
      0 ≤ (airyRemainder .ai N x).re * (airyExpansionCoeff .ai N).re :=
  RealRemainders.pack (a := 5 / 6) (β := -1 / 6) (by norm_num)
    (by have := (Nat.cast_nonneg N : (0 : ℝ) ≤ N); linarith) hx
    (f := fun z => airyAi z / airyPrefactor .ai z) (RealRemainders.ai_representation hx)
        RotatedExpansions.coeff_ai

/-- First-neglected-term remainder bound and its sign, DLMF §9.7(iii). -/
theorem airyAiDeriv_real_error {x : ℝ} (hx : 0 < x) {N : ℕ} (hN : 1 ≤ N) :
    ‖airyRemainder .aiDeriv N x‖ ≤
      ‖airyExpansionCoeff .aiDeriv N / airyZetaComplex x ^ N‖ ∧
      0 ≤ (airyRemainder .aiDeriv N x).re * (airyExpansionCoeff .aiDeriv N).re :=
  RealRemainders.pack (a := 7 / 6) (β := 1 / 6) (by norm_num)
    (by have : (1 : ℝ) ≤ N := by exact_mod_cast hN
        linarith) hx
    (f := fun z => airyAiDeriv z / airyPrefactor .aiDeriv z)
        (RealRemainders.aiDeriv_representation hx)
    RotatedExpansions.coeff_aiDeriv

end DLMF.Airy
end
