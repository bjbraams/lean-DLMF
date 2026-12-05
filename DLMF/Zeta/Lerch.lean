/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Zeta.Basic.LerchProperties
public import DLMF.Zeta.Lerch.Barnes
public import DLMF.Zeta.Lerch.Hermite
public import DLMF.Zeta.Lerch.LogarithmicExpansion
public import DLMF.Zeta.Lerch.LogarithmicIntegerExpansion
public import DLMF.Zeta.Lerch.LogarithmicIntegerShift
import DLMF.Zeta.Hurwitz.SeriesAndContinuation
import DLMF.Zeta.Basic.PolylogProperties
import DLMFMathlib.Analysis.Complex.VerticalResidues
import DLMFMathlib.Analysis.Complex.PowerSeriesOperations
import DLMFMathlib.Analysis.Complex.BarnesResidue
import DLMFMathlib.Analysis.Fourier.HorizontalStrip
import TauCeti.Analysis.Contour.Residue.Basic
import TauCeti.Analysis.Contour.Residue.Quotient
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Meromorphic.Basic

/-!
# Lerch's transcendent

Lerch's transcendent `Φ(z, s, a)` (DLMF §25.14): definition by series and analytic
continuation, special cases, expansions, recurrence and integral representations.

## Main definitions

Lerch's series `lerchPhiSeries` (DLMF 25.14.1) and Lerch's transcendent `lerchPhi`
(DLMF §25.14(i)) are defined in `DLMF.Zeta.Basic.Polylog`.

* `LerchParamAdmissible`: DLMF's conditions on `a` in 25.14.1.

## Main results

* `exists_lerchPhi_continuation`, `exists_lerchPhi_continuation'`, `analyticOnNhd_lerchPhi`:
  convergence and continuation (DLMF §25.14(i)).
* `hasSum_lerchPhi`, `hasSum_lerchPhi_of_norm_eq_one`, `hasSum_lerchPhi_of_norm_eq_one'`: the series
  25.14.1 in the unit disk and on the unit circle.
* `hurwitzZetaComplex_eq_lerchPhi`, `polylog_eq_mul_lerchPhi`: DLMF 25.14.2–25.14.3.
* `hasSum_lerchPhi_log`, `hasSum_lerchPhi_log_nat`: expansions about `z = 1`
  (DLMF 25.14.3_1–25.14.3_2).
* `mul_lerchPhi_one_eq_hypergeometric`: DLMF 25.14.3_3.
* `lerchPhi_eq_add_nat`: the recurrence DLMF 25.14.4.
* `lerchPhi_eq_integral`, `tendsto_lerchPhi_hermite`: DLMF 25.14.5–25.14.6.
* `lerchPhi_transformation`: Lerch's transformation formula DLMF 25.14.7.
* `lerchPhi_neg_eq_mellinBarnes`: the Mellin–Barnes integral DLMF 25.14.8.
* `hasSum_lerchPhi_neg_large`: the large-`z` expansion DLMF 25.14.9.

## Implementation notes

`lerchPhi z s a` is, for fixed `s`, `a`, the analytic continuation in `z` of the series from the
unit disk to the cut plane `ℂ \ [1, ∞)`, chosen as for `DLMF.Zeta.polylog`
(`slitContinuation`), and the series itself on `[1, ∞)` (so `Φ(1, s, a) = ζ(s, a)` for
`Re s > 1`). Powers are principal. DLMF's parameter conditions (`|ph a| < π` if `s ∉ ℤ`;
`a ≠ 0, -1, -2, …` if `s = 1, 2, …`; any `a` if `s = 0, -1, -2, …`) are
`LerchParamAdmissible s a`.

Domain of Lerch's transformation formula 25.14.7: DLMF prints no conditions. Numerically
(mpmath, 150 sample points) the formula holds for `0 < Re a < 1` and `0 < |z| < 1` and fails in
general for `Re a ∉ (0, 1)` (e.g. `a = 1.6 + 0.2i`, `a = -0.4 + 0.3i`, `a = 1`) and for
`|z| ≥ 1` (e.g. `z = 0.6 - 0.8i`, `z = 3 + 0.4i` with `Im a < 0`); it is stated on the verified
domain with `s ≠ n + 1` for every natural `n`. At positive integer orders the factor
`Γ(1-s)` has a pole, so the transformation requires a limit rather than pointwise evaluation
of its factors.

25.14.9 is a convergent expansion for `|z| > 1` (the second sum diverges for `|z| < 1`); it is
stated as an exact identity for `|z| > 1`, `|ph z| < π` (for `m ≥ 1` also `a ≠ 1, 2, …`, as
DLMF requires, and `a ≠ 0, -1, …`, needed for `Φ(-z, m, a)`).
-/

public section

open Complex Filter Set MeasureTheory
open scoped Nat Real Topology

noncomputable section

namespace DLMF.Zeta


/-- **Hurwitz zeta as a special case** (DLMF 25.14.2): `ζ(s, a) = Φ(1, s, a)` for `Re s > 1`,
`a ≠ 0, -1, -2, …`. -/
@[dlmf 25.14.E2]
theorem hurwitzZetaComplex_eq_lerchPhi {s a : ℂ} (hs : 1 < s.re) (ha : ∀ m : ℕ, a ≠ -m) :
    hurwitzZetaComplex s a = lerchPhi 1 s a := by
  have h1 : (1 : ℂ) ∉ slitOne := by simp [slitOne]
  simp only [lerchPhi, h1, ↓reduceIte, lerchPhiSeries, one_pow]
  rw [← (hasSum_hurwitzZetaComplex hs ha).tsum_eq]
  simp_rw [add_comm]

/-- **The polylogarithm as a special case** (DLMF 25.14.3): `Li_s(z) = z Φ(z, s, 1)` for `Re s > 1`,
`|z| ≤ 1`. -/
@[dlmf 25.14.E3]
theorem polylog_eq_mul_lerchPhi {s z : ℂ} (hs : 1 < s.re) (hz : ‖z‖ ≤ 1) :
    polylog s z = z * lerchPhi z s 1 := by
  have hp : LerchParamAdmissible s 1 :=
    ⟨fun _ => Or.inl (by simp), fun _ m hm => by
      have := congrArg Complex.re hm; simp at this; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]⟩
  have hc : ‖z‖ < 1 ∨ (‖z‖ = 1 ∧ 1 < s.re) := by
    rcases hz.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hs⟩
  have hL := (hasSum_lerchPhi_of_lerchParamAdmissible hp hc).mul_left z
  have hP : HasSum (fun n : ℕ => z ^ (n + 1) / ((n : ℂ) + 1) ^ s) (polylog s z) := by
    rcases hc with h | ⟨h, -⟩
    · exact hasSum_polylog h
    · exact hasSum_polylog_of_norm_eq_one hs h
  refine hP.unique (hL.congr_fun fun n => ?_)
  rw [pow_succ, add_comm (1 : ℂ)]
  ring

/-- **Expansion about `z = 1`** (DLMF 25.14.3_1): for `|ln z| < 2π`, `s ≠ 1, 2, 3, …`,
`a ≠ 0, -1, -2, …`,
`z^a Φ(z, s, a) = Γ(1-s)(-ln z)^{s-1} + ∑_{n≥0} ζ(s-n, a)(ln z)ⁿ/n!`. We take `z ∈ ℂ \ [1, ∞)`,
`z ≠ 0` (on the cut the principal branch is not defined) and DLMF's conditions on `a`. -/
@[dlmf 25.14.E3_1]
theorem hasSum_lerchPhi_log {z s a : ℂ} (hs : ∀ n : ℕ, s ≠ n + 1) (ha : LerchParamAdmissible s a)
    (ha' : ∀ m : ℕ, a ≠ -m) (hz : z ∈ slitOne) (hz0 : z ≠ 0)
    (hlog : ‖Complex.log z‖ < 2 * π) :
    HasSum (fun n : ℕ => hurwitzZetaComplex (s - n) a * Complex.log z ^ n / n !)
      (z ^ a * lerchPhi z s a - Gamma (1 - s) * (-Complex.log z) ^ (s - 1)) := by
  exact LerchLogarithmic.hasSum_lerchPhi_log hs ha ha' hz hz0 hlog

/-- **Expansion about `z = 1`, integer order** (DLMF 25.14.3_2): for `m = 2, 3, …`, `|ln z| < 2π`,
`a ≠ 0, -1, -2, …`, `z^a Φ(z, m, a) = ∑'_{n≥0} ζ(m-n, a)(ln z)ⁿ/n! + ((ln z)^{m-1}/(m-1)!)
(ψ(m) - ψ(a) - ln(-ln z))`, the prime omitting `n = m - 1`; `z ∈ ℂ \ [1, ∞)`, `z ≠ 0`. -/
@[dlmf 25.14.E3_2]
theorem hasSum_lerchPhi_log_nat {m : ℕ} (hm : 2 ≤ m) {z a : ℂ} (ha : ∀ k : ℕ, a ≠ -k)
    (hz : z ∈ slitOne) (hz0 : z ≠ 0) (hlog : ‖Complex.log z‖ < 2 * π) :
    HasSum (fun n : ℕ => if n = m - 1 then 0 else
        hurwitzZetaComplex ((m : ℂ) - n) a * Complex.log z ^ n / n !)
      (z ^ a * lerchPhi z m a - Complex.log z ^ (m - 1) / (m - 1)! *
        (digamma m - digamma a - Complex.log (-Complex.log z))) := by
  exact LerchLogarithmic.hasSum_lerchPhi_log_nat_of_right hm hz hz0 hlog ha
    (fun A hA => LerchLogarithmic.hasSum_lerchPhi_log_nat_of_re_pos hA hm hz hz0 hlog)

/-- **Order one** (DLMF 25.14.3_3): `a Φ(z, 1, a) = F(a, 1; a+1; z)` (Gauss's hypergeometric
function) for `|z| < 1`, `a ≠ 0, -1, -2, …`. -/
@[dlmf 25.14.E3_3]
theorem mul_lerchPhi_one_eq_hypergeometric {z a : ℂ} (hz : ‖z‖ < 1) (ha : ∀ m : ℕ, a ≠ -m) :
    a * lerchPhi z 1 a = ordinaryHypergeometric a 1 (a + 1) z := by
  have hP : ∀ n : ℕ,
      (ascPochhammer ℂ n).eval a * (a + n) = a * (ascPochhammer ℂ n).eval (a + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
      push_cast
      linear_combination (a + 1 + n) * ih
  have hcoef : ∀ n : ℕ, ((n ! : ℂ)⁻¹ * (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval 1 *
      ((ascPochhammer ℂ n).eval (a + 1))⁻¹) = a / (a + n) := by
    intro n
    have hn : a + n ≠ 0 := fun h => ha n (by linear_combination h)
    have hq : (ascPochhammer ℂ n).eval (a + 1) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨k, -, hk⟩
      exact ha (k + 1) (by push_cast; linear_combination hk)
    rw [ascPochhammer_eval_one]
    have hf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    field_simp
    linear_combination hP n
  have hp : LerchParamAdmissible 1 a :=
    ⟨fun h => absurd rfl (by exact_mod_cast h 1), fun _ m hm => ha m hm⟩
  rw [ordinaryHypergeometric_eq_tsum, ← ((hasSum_lerchPhi hp hz).mul_left a).tsum_eq]
  congr 1; funext n
  rw [hcoef n, smul_eq_mul, cpow_one]
  ring

/-! ### §25.14(ii) Properties -/

/-- **Integral representation** (DLMF 25.14.5):
`Φ(z, s, a) = (1/Γ(s)) ∫_0^∞ x^{s-1} e^{-ax}/(1 - z e^{-x}) dx` for `Re s > 1`, `Re a > 0` if
`z = 1`, and `Re s > 0`, `Re a > 0` if `z ∈ ℂ \ [1, ∞)`. -/
@[dlmf 25.14.E5]
theorem lerchPhi_eq_integral {z s a : ℂ} (ha : 0 < a.re)
    (h : (z = 1 ∧ 1 < s.re) ∨ (z ∈ slitOne ∧ 0 < s.re)) :
    lerchPhi z s a = 1 / Gamma s *
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * cexp (-(a * x)) / (1 - z * cexp (-(x : ℂ))) := by
  rw [one_div]
  rcases h with ⟨rfl, hs⟩ | ⟨hz, hs⟩
  · have h1' : (1 : ℂ) ∉ slitOne := by simp [slitOne]
    simp only [lerchPhi, h1', ↓reduceIte, lerchPhiSeries]
    exact (hasSum_lerch_lerchIntegral (by linarith) ha (Or.inr ⟨by simp, hs⟩)).tsum_eq
  · obtain ⟨F, hF⟩ := exists_isLerchContinuation s a
    rw [lerchPhi_eq_of_isLerchContinuation hF hz, hF.eq_lerchInt hs ha hz]
    rfl

/-- **Hermite-type formula** (DLMF 25.14.6): `Φ(z, s, a) = a^{-s}/2 + ∫_0^∞ z^x/(a+x)^s dx
- 2 ∫_0^∞ sin(x ln z - s arctan(x/a))/((a²+x²)^{s/2}(e^{2πx}-1)) dx` for `Re a > 0` if `|z| < 1`
(and `z ≠ 0`), and `Re s > 1`, `Re a > 0` if `|z| = 1` (then the first integral converges
absolutely and is the limit of `∫_0^X`). Principal branches throughout. -/
@[dlmf 25.14.E6]
theorem tendsto_lerchPhi_hermite {z s a : ℂ} (ha : 0 < a.re)
    (h : (0 < ‖z‖ ∧ ‖z‖ < 1) ∨ (‖z‖ = 1 ∧ 1 < s.re)) :
    Tendsto (fun X : ℝ => a ^ (-s) / 2 + (∫ x in (0 : ℝ)..X, z ^ (x : ℂ) / (a + x) ^ s) -
        2 * ∫ x in Ioi (0 : ℝ), Complex.sin (x * Complex.log z - s * Complex.arctan (x / a)) /
          ((a ^ 2 + (x : ℂ) ^ 2) ^ (s / 2) * (Real.exp (2 * π * x) - 1 : ℝ))) atTop
      (𝓝 (lerchPhi z s a)) := by
  exact LerchHermite.tendsto_integral_hermite ha h

/-- **Lerch's transformation formula** (DLMF 25.14.7), on the verified domain `0 < Re a < 1`,
`0 < |z| < 1`, with `s ≠ n + 1` for every natural `n` (see the module docstring):
`Φ(z, s, a) = (i(2π)^{s-1}/z^a) Γ(1-s) (e^{-πis/2} Φ(e^{-2πia}, 1-s, ln z/(2πi))
 - e^{πi(2a + s/2)} Φ(e^{2πia}, 1-s, 1 - ln z/(2πi)))`, principal `ln z` and `z^a`. -/
@[dlmf 25.14.E7]
theorem lerchPhi_transformation {z s a : ℂ} (ha0 : 0 < a.re) (ha1 : a.re < 1) (hz0 : z ≠ 0)
    (hz : ‖z‖ < 1) (hs : ∀ n : ℕ, s ≠ (n : ℂ) + 1) :
    lerchPhi z s a = I * (2 * π) ^ (s - 1) / z ^ a * Gamma (1 - s) *
      (cexp (-π * I * s / 2) *
          lerchPhi (cexp (-2 * π * I * a)) (1 - s) (Complex.log z / (2 * π * I)) -
        cexp (π * I * (2 * a + s / 2)) *
          lerchPhi (cexp (2 * π * I * a)) (1 - s) (1 - Complex.log z / (2 * π * I))) := by
  sorry

/-- **Mellin–Barnes integral** (DLMF 25.14.8): for `|ph z| < π`, `Re a > 0` and `max(-Re a, -1) <
σ < 0`, `Φ(-z, s, a) = (1/2πi) ∫_{σ-i∞}^{σ+i∞} Γ(1+t)Γ(-t) z^t/(a+t)^s dt`.
Stronger than DLMF, which additionally assumes `0 < a.re`. -/
@[dlmf 25.14.E8 "stronger than DLMF: redundant hypotheses omitted"]
theorem lerchPhi_neg_eq_mellinBarnes' {z s a : ℂ} (hz : z ∈ slitPlane)  {σ : ℝ}
    (hσ1 : max (-a.re) (-1) < σ) (hσ2 : σ < 0) :
    lerchPhi (-z) s a = 1 / (2 * π) *
      ∫ y : ℝ, Gamma (1 + (σ + y * I)) * Gamma (-(σ + y * I)) * z ^ (σ + y * I) /
        (a + (σ + y * I)) ^ s := by
  exact LerchBarnes.lerchPhi_neg_eq_integral hz
    ((le_max_right (-a.re) (-1)).trans_lt hσ1) hσ2
    (by have h := (le_max_left (-a.re) (-1)).trans_lt hσ1; linarith)

-- `_ha` is a hypothesis of the source statement; the proof does not use it.
/-- **Mellin–Barnes integral** (DLMF 25.14.8): for `|ph z| < π`, `Re a > 0` and
`max(-Re a, -1) < σ < 0`,
`Φ(-z, s, a) = (1/2πi) ∫_{σ-i∞}^{σ+i∞} Γ(1+t)Γ(-t) z^t/(a+t)^s dt`. -/
@[dlmf 25.14.E8]
theorem lerchPhi_neg_eq_mellinBarnes {z s a : ℂ} (hz : z ∈ slitPlane) (_ha : 0 < a.re) {σ : ℝ}
    (hσ1 : max (-a.re) (-1) < σ) (hσ2 : σ < 0) :
    lerchPhi (-z) s a = 1 / (2 * π) *
      ∫ y : ℝ, Gamma (1 + (σ + y * I)) * Gamma (-(σ + y * I)) * z ^ (σ + y * I) /
        (a + (σ + y * I)) ^ s := by
  exact lerchPhi_neg_eq_mellinBarnes' (z := z) (s := s) (a := a) (hz := hz) (σ := σ) (hσ1 := hσ1)
    (hσ2 := hσ2)

namespace LerchLarge

/-! ### DLMF 25.14.9 by closing the Barnes contour of 25.14.8 to the left

For `Re a > 0` the Barnes integral 25.14.8 along `Re t = σ` is moved to the lines
`Re t = -N - 1/2`, crossing the simple poles at `t = -1, …, -N` and, for `m ≥ 1`, the pole of
order `m` at `t = -a`; the integrals along the new lines tend to zero because `|z| > 1`. The
general case follows from the recurrence 25.14.4. -/

/-- The Barnes integrand of DLMF 25.14.8 at integer order, written with the reflection formula:
`-π z^t (a+t)^{-m} / sin(πt)`, with `z^t = exp(t log z)`. -/
@[expose]
def integrand (z a : ℂ) (m : ℤ) (t : ℂ) : ℂ :=
  -π * cexp (Complex.log z * t) * (a + t) ^ (-m) / Complex.sin (π * t)

/-- The integrand as a quotient of its numerator by `sin(πt)`. -/
theorem integrand_eq_div (z a : ℂ) (m : ℤ) : integrand z a m =
    fun t => (-π * cexp (Complex.log z * t) * (a + t) ^ (-m)) / Complex.sin (π * t) := rfl

/-- The Barnes integrand agrees with the reflected form. -/
theorem kernel_eq_integrand {z : ℂ} (hz : z ≠ 0) (a : ℂ) (m : ℤ) (t : ℂ) :
    Gamma (1 + t) * Gamma (-t) * z ^ t / (a + t) ^ (m : ℂ) = integrand z a m t := by
  have hG : Gamma (1 + t) * Gamma (-t) = π / -Complex.sin (π * t) := by
    have h := Complex.Gamma_mul_Gamma_one_sub (1 + t)
    rw [show 1 - (1 + t) = -t by ring, mul_add, mul_one, show (π : ℂ) + π * t = π * t + π by ring,
      Complex.sin_add_pi] at h
    rw [h]
  rw [hG, cpow_def_of_ne_zero hz, cpow_intCast, integrand, zpow_neg, div_neg]
  ring

/-- The `(a+t)^{-m}` factor is analytic away from `-a`, and everywhere when `m ≤ 0`. -/
theorem analyticAt_zpow_neg {a t : ℂ} {m : ℤ} (h : 1 ≤ m → a + t ≠ 0) :
    AnalyticAt ℂ (fun t => (a + t) ^ (-m)) t := by
  by_cases hm : 1 ≤ m
  · exact (analyticAt_const.add analyticAt_id).zpow (h hm)
  · exact (analyticAt_const.add analyticAt_id).zpow_nonneg (by omega)

/-- The numerator of the integrand is analytic where the power factor is. -/
theorem analyticAt_numerator {z a t : ℂ} {m : ℤ} (h : 1 ≤ m → a + t ≠ 0) :
    AnalyticAt ℂ (fun t => -π * cexp (Complex.log z * t) * (a + t) ^ (-m)) t :=
  (analyticAt_const.mul (analyticAt_const.mul analyticAt_id).cexp).mul (analyticAt_zpow_neg h)

/-- `sin(πt)` is analytic. -/
theorem analyticAt_sin_mul (t : ℂ) : AnalyticAt ℂ (fun t => Complex.sin (π * t)) t :=
  analyticAt_sin.comp (analyticAt_const.mul analyticAt_id)

/-- The integrand is meromorphic everywhere. -/
private theorem meromorphicAt_integrand (z a : ℂ) (m : ℤ) (t : ℂ) :
    MeromorphicAt (integrand z a m) t := by
  have h1 : MeromorphicAt (fun t => -π * cexp (Complex.log z * t)) t :=
    (analyticAt_const.mul (analyticAt_const.mul analyticAt_id).cexp).meromorphicAt
  have h2 : MeromorphicAt (fun t => (a + t) ^ (-m)) t :=
    (analyticAt_const.add analyticAt_id).meromorphicAt.zpow _
  exact (h1.mul h2).div (analyticAt_sin_mul t).meromorphicAt

/-- The integrand is differentiable off the integers and off `-a` (when `m ≥ 1`). -/
theorem differentiableAt_integrand {z a t : ℂ} {m : ℤ} (h : 1 ≤ m → a + t ≠ 0)
    (ht : ∀ k : ℤ, t ≠ k) : DifferentiableAt ℂ (integrand z a m) t := by
  have hs : Complex.sin (π * t) ≠ 0 := by
    rw [Ne, Complex.sin_eq_zero_iff]
    rintro ⟨k, hk⟩
    exact ht k (mul_left_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) (by rw [hk]; ring))
  exact (analyticAt_numerator h).differentiableAt.div
    (analyticAt_sin_mul t).differentiableAt hs

/-- Residue at a negative integer `-(n+1)`. -/
private theorem residue_integrand_neg_nat {z a : ℂ} (hz : z ≠ 0) {m : ℤ}
    (ha : 1 ≤ m → ∀ k : ℤ, a ≠ k) (n : ℕ) :
    TauCeti.Contour.residue (integrand z a m) (-((n : ℂ) + 1)) =
      -((-z) ^ (-((n + 1 : ℕ) : ℤ)) / (a - (n + 1 : ℕ)) ^ m) := by
  have hne : 1 ≤ m → a + -((n : ℂ) + 1) ≠ 0 := fun hm h =>
    ha hm (n + 1) (by push_cast; linear_combination h)
  have hh0 : Complex.sin (π * -((n : ℂ) + 1)) = 0 := by
    rw [Complex.sin_eq_zero_iff]
    exact ⟨-((n : ℤ) + 1), by push_cast; ring⟩
  have hd : deriv (fun t => Complex.sin (π * t)) (-((n : ℂ) + 1)) = π * (-1) ^ (n + 1) := by
    have h := ((hasDerivAt_id (-((n : ℂ) + 1))).const_mul (π : ℂ)).csin
    simp only [id, mul_one] at h
    rw [h.deriv, mul_neg, Complex.cos_neg, show (π : ℂ) * ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) * π by
      push_cast; ring, show ((n + 1 : ℕ) : ℂ) * π = (((n + 1 : ℕ) * π : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, Real.cos_nat_mul_pi]
    push_cast
    ring
  have hd0 : deriv (fun t => Complex.sin (π * t)) (-((n : ℂ) + 1)) ≠ 0 := by
    rw [hd]
    exact mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (pow_ne_zero _ (by norm_num))
  rw [integrand_eq_div, TauCeti.Contour.residue_div_of_zero_deriv_ne_zero
    (analyticAt_numerator hne) (analyticAt_sin_mul _) hh0 hd0, hd]
  have he : cexp (Complex.log z * -((n : ℂ) + 1)) = z ^ (-((n + 1 : ℕ) : ℤ)) := by
    rw [← cpow_def_of_ne_zero hz, ← cpow_intCast]
    push_cast
    ring_nf
  have hneg : (-z) ^ (-((n + 1 : ℕ) : ℤ)) = (-1) ^ (n + 1) * z ^ (-((n + 1 : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, neg_pow, mul_inv, ← inv_pow, inv_neg,
      inv_one]
  rw [he, hneg, div_eq_mul_inv _ (_ * _), mul_inv, ← inv_pow, inv_neg, inv_one, zpow_neg,
    show a + -((n : ℂ) + 1) = a - ((n + 1 : ℕ) : ℂ) by push_cast; ring]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  rw [zpow_neg, one_div]

/-- The finite logarithmic sum of DLMF 25.14.9 (empty for `m ≤ 0`). -/
@[expose]
def logSum (z a : ℂ) (m : ℤ) : ℂ :=
  -(π : ℂ) / z ^ a * ∑ n ∈ Finset.range m.toNat,
    iteratedDeriv n (fun t : ℂ => 1 / Complex.sin (π * (t - a))) 0 / n ! *
      Complex.log z ^ (m.toNat - n - 1) / Gamma (m - n)

/-- `sin(πa) ≠ 0` for non-integer `a`. -/
theorem sin_ne_zero_of_ne_int {a : ℂ} (ha : ∀ k : ℤ, a ≠ k) : Complex.sin (π * a) ≠ 0 := by
  rw [Ne, Complex.sin_eq_zero_iff]
  rintro ⟨k, hk⟩
  exact ha k (mul_left_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) (by rw [hk]; ring))

/-- Taylor coefficients of `exp(Lτ) h(τ)` at `0` as a convolution. -/
theorem iteratedDeriv_exp_mul_div {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (L : ℂ) (k : ℕ) :
    iteratedDeriv k (fun τ => cexp (L * τ) * h τ) 0 / k ! =
      ∑ n ∈ Finset.range (k + 1), iteratedDeriv n h 0 / n ! * (L ^ (k - n) / (k - n) !) := by
  have hf : ContDiffAt ℂ k (fun τ => cexp (L * τ)) 0 :=
    (analyticAt_const.mul analyticAt_id).cexp.contDiffAt
  have h1 := iteratedDeriv_mul_div_factorial k hf hh.contDiffAt
  simp only [iteratedDeriv_cexp_const_mul, mul_zero, Complex.exp_zero, mul_one] at h1
  rw [show (fun τ => cexp (L * τ) * h τ) = (fun τ => cexp (L * τ)) * h from rfl, h1,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [show k + 1 - 1 - n = k - n by omega, show k - (k - n) = n by omega]
  ring

/-- Residue at `-a` of order `k+1`. -/
private theorem residue_integrand_neg_a {z a : ℂ} (hz : z ≠ 0) (ha : ∀ j : ℤ, a ≠ j) (k : ℕ) :
    TauCeti.Contour.residue (integrand z a ((k + 1 : ℕ) : ℤ)) (-a) =
      logSum z a ((k + 1 : ℕ) : ℤ) := by
  have hs : Complex.sin (π * -a) ≠ 0 := sin_ne_zero_of_ne_int (a := -a) fun j h =>
    ha (-j) (by push_cast; linear_combination -h)
  set g : ℂ → ℂ := fun t => -π * cexp (Complex.log z * t) / Complex.sin (π * t) with hgdef
  have hfun : integrand z a ((k + 1 : ℕ) : ℤ) = fun t => g t / (t - -a) ^ (k + 1) := by
    funext t
    rw [integrand, zpow_neg, zpow_natCast, show t - -a = a + t by ring, hgdef]
    ring
  have hg : AnalyticAt ℂ g (-a) :=
    ((analyticAt_const.mul (analyticAt_const.mul analyticAt_id).cexp)).div
      (analyticAt_sin_mul _) hs
  rw [hfun, TauCeti.Contour.residue_div_sub_pow_of_analyticAt hg k]
  have hshift := congrFun (iteratedDeriv_comp_const_add (f := g) (s := -a) (n := k)) 0
  rw [add_zero] at hshift
  rw [← hshift]
  have hsh : (fun τ => g (-a + τ)) = fun τ => (-π * cexp (Complex.log z * -a)) *
      (cexp (Complex.log z * τ) * (1 / Complex.sin (π * (τ - a)))) := by
    funext τ
    simp only [hgdef]
    rw [mul_add, Complex.exp_add, show (π : ℂ) * (-a + τ) = π * (τ - a) by ring]
    ring
  have hh : AnalyticAt ℂ (fun τ : ℂ => 1 / Complex.sin (π * (τ - a))) 0 := by
    refine analyticAt_const.div ((analyticAt_sin_mul _).comp
      (analyticAt_id.sub analyticAt_const)) ?_
    simpa using hs
  have hc : ContDiffAt ℂ k
      (fun τ => cexp (Complex.log z * τ) * (1 / Complex.sin (π * (τ - a)))) 0 :=
    (((analyticAt_const.mul analyticAt_id).cexp).mul hh).contDiffAt
  rw [hsh, iteratedDeriv_const_mul _ hc, mul_div_assoc, iteratedDeriv_exp_mul_div hh, logSum,
    Int.toNat_natCast, cpow_def_of_ne_zero hz, mul_neg, Complex.exp_neg, neg_div, div_eq_mul_inv,
    neg_mul]
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hG : Gamma ((((k + 1 : ℕ) : ℤ) : ℂ) - n) = ((k - n) ! : ℂ) := by
    rw [show (((k + 1 : ℕ) : ℤ) : ℂ) - n = ((k - n : ℕ) : ℂ) + 1 by push_cast [hn']; ring,
      Complex.Gamma_nat_eq_factorial]
  rw [hG, show k + 1 - n - 1 = k - n by omega]
  ring

/-- A power bound for `x^{-m}` away from zero. -/
theorem norm_zpow_neg_le {x : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hx : ρ ≤ ‖x‖) (m : ℤ) :
    ‖x ^ (-m)‖ ≤ (ρ⁻¹ * (1 + ‖x‖)) ^ m.natAbs := by
  have hx0 : 0 < ‖x‖ := hρ.trans_le hx
  have h1 : 1 ≤ ρ⁻¹ := one_le_inv₀ hρ |>.mpr hρ1
  rw [norm_zpow]
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [zpow_neg, zpow_natCast, Int.natAbs_natCast, ← inv_pow]
    calc ‖x‖⁻¹ ^ k ≤ ρ⁻¹ ^ k := pow_le_pow_left₀ (by positivity) (inv_anti₀ hρ hx) k
      _ ≤ (ρ⁻¹ * (1 + ‖x‖)) ^ k := pow_le_pow_left₀ (by positivity)
        (le_mul_of_one_le_right (by positivity) (by linarith)) k
  · obtain ⟨k, hk⟩ := Int.exists_eq_neg_ofNat hm.le
    subst hk
    rw [neg_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    exact pow_le_pow_left₀ (by positivity)
      (by nlinarith [norm_nonneg x]) k

/-- The master bound for the integrand at `x + iy`. -/
theorem norm_integrand_le {z a : ℂ} (m : ℤ) {x y ρ S : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hρa : ρ ≤ ‖a + (x + y * I)‖) (hS : 0 < S)
    (hsin : S * Real.exp (π * |y|) ≤ ‖Complex.sin (π * (x + y * I))‖) :
    ‖integrand z a m (x + y * I)‖ ≤ π * Real.exp (Real.log ‖z‖ * x) *
      (ρ⁻¹ * (1 + ‖a‖ + |x| + |y|)) ^ m.natAbs / S * Real.exp (-((π - |arg z|) * |y|)) := by
  have hexp : ‖cexp (Complex.log z * (x + y * I))‖ ≤
      Real.exp (Real.log ‖z‖ * x) * Real.exp (|arg z| * |y|) := by
    rw [norm_exp, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    simp only [mul_re, log_re, log_im, add_re, ofReal_re, mul_im, ofReal_im, I_re, I_im,
      add_im]
    nlinarith [neg_abs_le (arg z * y), abs_mul (arg z) y]
  have hpow : ‖(a + (x + y * I)) ^ (-m)‖ ≤ (ρ⁻¹ * (1 + ‖a‖ + |x| + |y|)) ^ m.natAbs := by
    refine (norm_zpow_neg_le hρ hρ1 hρa m).trans (pow_le_pow_left₀ (by positivity) ?_ _)
    have : ‖a + (x + y * I)‖ ≤ ‖a‖ + |x| + |y| := by
      refine (norm_add_le _ _).trans ?_
      have := norm_add_le (x : ℂ) (y * I)
      simp only [norm_mul, norm_real, Real.norm_eq_abs, norm_I, mul_one] at this
      linarith
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hsin0 : 0 < ‖Complex.sin (π * (x + y * I))‖ := lt_of_lt_of_le (by positivity) hsin
  rw [integrand, norm_div, norm_mul, norm_mul, norm_neg, norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, div_le_iff₀ hsin0]
  calc π * ‖cexp (Complex.log z * (x + y * I))‖ * ‖(a + (x + y * I)) ^ (-m)‖
      ≤ π * (Real.exp (Real.log ‖z‖ * x) * Real.exp (|arg z| * |y|)) *
        (ρ⁻¹ * (1 + ‖a‖ + |x| + |y|)) ^ m.natAbs := by gcongr
    _ = π * Real.exp (Real.log ‖z‖ * x) * (ρ⁻¹ * (1 + ‖a‖ + |x| + |y|)) ^ m.natAbs / S *
        Real.exp (-((π - |arg z|) * |y|)) * (S * Real.exp (π * |y|)) := by
      rw [show Real.exp (|arg z| * |y|) = Real.exp (-((π - |arg z|) * |y|)) *
        Real.exp (π * |y|) by rw [← Real.exp_add]; ring_nf]
      field_simp
    _ ≤ _ := by gcongr

/-- The bound on a vertical line `Re t = c`. -/
theorem norm_integrand_line_le {z a : ℂ} (m : ℤ) {c ρ S : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hρa : ρ ≤ |a.re + c|) (hS : 0 < S) (hSc : S ≤ |Real.sin (π * c)| / 2) (y : ℝ) :
    ‖integrand z a m (c + y * I)‖ ≤ π * Real.exp (Real.log ‖z‖ * c) *
      (ρ⁻¹ * (1 + ‖a‖ + |c|)) ^ m.natAbs / S *
        ((1 + |y|) ^ m.natAbs * Real.exp (-((π - |arg z|) * |y|))) := by
  have hρa' : ρ ≤ ‖a + (c + y * I)‖ := hρa.trans (by
    refine (le_of_eq ?_).trans (abs_re_le_norm _)
    simp)
  have hsin : S * Real.exp (π * |y|) ≤ ‖Complex.sin (π * (c + y * I))‖ :=
    (mul_le_mul_of_nonneg_right hSc (by positivity)).trans
      (BarnesResidue.abs_sin_mul_exp_le_norm_sin c y)
  refine (norm_integrand_le m hρ hρ1 hρa' hS hsin).trans (le_of_eq_of_le rfl ?_)
  have hk : (ρ⁻¹ * (1 + ‖a‖ + |c| + |y|)) ^ m.natAbs ≤
      (ρ⁻¹ * (1 + ‖a‖ + |c|)) ^ m.natAbs * (1 + |y|) ^ m.natAbs := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [abs_nonneg y, abs_nonneg c, norm_nonneg a]
  calc π * Real.exp (Real.log ‖z‖ * c) * (ρ⁻¹ * (1 + ‖a‖ + |c| + |y|)) ^ m.natAbs / S *
        Real.exp (-((π - |arg z|) * |y|))
      ≤ π * Real.exp (Real.log ‖z‖ * c) *
        ((ρ⁻¹ * (1 + ‖a‖ + |c|)) ^ m.natAbs * (1 + |y|) ^ m.natAbs) / S *
        Real.exp (-((π - |arg z|) * |y|)) := by gcongr
    _ = _ := by ring

/-- `|arg z| < π` on the slit plane. -/
theorem abs_arg_lt_pi {z : ℂ} (hz : z ∈ slitPlane) : |arg z| < π :=
  abs_lt.mpr ⟨neg_pi_lt_arg z, (arg_le_pi z).lt_of_ne (slitPlane_arg_ne_pi hz)⟩

/-- The integrand is continuous along a vertical line avoiding its poles. -/
theorem continuous_integrand_line {z a : ℂ} (m : ℤ) {c : ℝ} (hc : Real.sin (π * c) ≠ 0)
    (hac : a.re + c ≠ 0) : Continuous fun y : ℝ => integrand z a m (c + y * I) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  refine ContinuousAt.comp (g := integrand z a m) ?_ (by fun_prop)
  refine (differentiableAt_integrand (fun _ h => hac ?_) fun k hk => hc ?_).continuousAt
  · simpa using congrArg Complex.re h
  · have := congrArg Complex.re hk
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, intCast_re] at this
    rw [show c = k by linarith, Real.sin_eq_zero_iff]
    exact ⟨k, by ring⟩

/-- The integrand is integrable along a vertical line avoiding its poles. -/
theorem integrable_integrand_line {z a : ℂ} (hz : z ∈ slitPlane) (m : ℤ) {c : ℝ}
    (hc : Real.sin (π * c) ≠ 0) (hac : a.re + c ≠ 0) :
    Integrable fun y : ℝ => integrand z a m (c + y * I) := by
  have hρ : 0 < min 1 |a.re + c| := lt_min one_pos (abs_pos.mpr hac)
  have hδ : 0 < π - |arg z| := sub_pos.mpr (abs_arg_lt_pi hz)
  refine ((Real.integrable_one_add_abs_pow_mul_exp_neg hδ m.natAbs).const_mul _).mono'
    (continuous_integrand_line m hc hac).aestronglyMeasurable
    (Eventually.of_forall fun y => norm_integrand_line_le m hρ (min_le_left _ _)
      (min_le_right _ _) (by positivity : 0 < |Real.sin (π * c)| / 2) le_rfl y)

/-- The bound on horizontal segments far from the real axis. -/
theorem norm_integrand_horizontal_le {z a : ℂ} (hz1 : 1 ≤ ‖z‖) (m : ℤ) {d c x T : ℝ}
    (hc0 : c ≤ 0) (hx : x ∈ Set.uIcc d c) (hdc : d ≤ c) (hT : 1 + ‖a‖ ≤ |T|) :
    ‖integrand z a m (x + T * I)‖ ≤ 4 * π * (1 + ‖a‖ + |d|) ^ m.natAbs *
      ((1 + |T|) ^ m.natAbs * Real.exp (-((π - |arg z|) * |T|))) := by
  rw [Set.uIcc_of_le hdc] at hx
  have hρa : 1 ≤ ‖a + (x + T * I)‖ := by
    refine le_trans ?_ (abs_im_le_norm _)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add]
    have h1 := abs_im_le_norm a
    have h2 : |T| - |a.im| ≤ |a.im + T| := by
      have := abs_sub_abs_le_abs_sub T (-a.im)
      rw [abs_neg, sub_neg_eq_add, add_comm] at this
      exact this
    linarith
  have hsin := BarnesResidue.exp_div_four_le_norm_sin x (y := T) (by linarith [norm_nonneg a])
  refine (norm_integrand_le m one_pos le_rfl hρa (by norm_num) hsin).trans ?_
  have hx' : |x| ≤ |d| := by
    rw [abs_of_nonpos (by linarith [hx.2]), abs_of_nonpos (by linarith)]
    linarith [hx.1]
  have he : Real.exp (Real.log ‖z‖ * x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (Real.log_nonneg hz1)
      (by linarith [hx.2]))
  have hk : (1⁻¹ * (1 + ‖a‖ + |x| + |T|)) ^ m.natAbs ≤
      (1 + ‖a‖ + |d|) ^ m.natAbs * (1 + |T|) ^ m.natAbs := by
    rw [← mul_pow, inv_one, one_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    nlinarith [abs_nonneg T, abs_nonneg d, norm_nonneg a]
  calc π * Real.exp (Real.log ‖z‖ * x) * (1⁻¹ * (1 + ‖a‖ + |x| + |T|)) ^ m.natAbs / (1 / 4) *
        Real.exp (-((π - |arg z|) * |T|))
      ≤ π * 1 * ((1 + ‖a‖ + |d|) ^ m.natAbs * (1 + |T|) ^ m.natAbs) / (1 / 4) *
        Real.exp (-((π - |arg z|) * |T|)) := by gcongr
    _ = _ := by ring

/-- The horizontal connector integrals tend to zero. -/
theorem tendsto_integral_horizontal {z a : ℂ} (hz : z ∈ slitPlane) (hz1 : 1 ≤ ‖z‖) (m : ℤ)
    {d c : ℝ} (hc0 : c ≤ 0) (hdc : d ≤ c) {l : Filter ℝ} (hl : Tendsto (fun T => |T|) l atTop) :
    Tendsto (fun T : ℝ => ∫ x in d..c, integrand z a m (x + T * I)) l (𝓝 0) := by
  have hδ : 0 < π - |arg z| := sub_pos.mpr (abs_arg_lt_pi hz)
  set K := 4 * π * (1 + ‖a‖ + |d|) ^ m.natAbs
  have hB := ((BarnesResidue.tendsto_one_add_pow_mul_exp_neg hδ m.natAbs).comp hl).const_mul
    (K * |c - d|)
  rw [mul_zero] at hB
  refine squeeze_zero_norm' ?_ hB
  filter_upwards [hl.eventually (eventually_ge_atTop (1 + ‖a‖))] with T hT
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun x hx =>
    norm_integrand_horizontal_le hz1 m hc0 (Set.uIoc_subset_uIcc hx) hdc hT).trans (le_of_eq ?_)
  simp only [Function.comp_apply]
  ring

/-- `|sin(π(-N-1/2))| = 1`. -/
theorem abs_sin_half_line (N : ℕ) : |Real.sin (π * (-(N : ℝ) - 1 / 2))| = 1 := by
  rw [show π * (-(N : ℝ) - 1 / 2) = -(N * π + π / 2) by ring, Real.sin_neg,
    Real.sin_add_pi_div_two, Real.cos_nat_mul_pi, abs_neg, abs_pow, abs_neg, abs_one, one_pow]

/-- The integrals along the lines `Re t = -N - 1/2` tend to zero. -/
theorem tendsto_integral_line {z a : ℂ} (hz : z ∈ slitPlane) (hz1 : 1 < ‖z‖) (m : ℤ) :
    Tendsto (fun N : ℕ => ∫ y : ℝ, integrand z a m (((-(N : ℝ) - 1 / 2 : ℝ) : ℂ) + y * I))
      atTop (𝓝 0) := by
  have hδ : 0 < π - |arg z| := sub_pos.mpr (abs_arg_lt_pi hz)
  have hlz : 0 < Real.log ‖z‖ := Real.log_pos hz1
  set k := m.natAbs
  set g : ℝ → ℝ := fun y => (1 + |y|) ^ k * Real.exp (-((π - |arg z|) * |y|))
  have hg := Real.integrable_one_add_abs_pow_mul_exp_neg hδ k
  set A := 1 + ‖a‖
  have hu : Tendsto (fun N : ℕ => (N : ℝ) + 1 / 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hB := ((BarnesResidue.tendsto_one_add_pow_mul_exp_neg hlz k).comp hu).const_mul
    (2 * π * A ^ k * ∫ y, g y)
  rw [mul_zero] at hB
  refine squeeze_zero_norm' ?_ hB
  filter_upwards [eventually_ge_atTop (⌈‖a‖⌉₊ + 2)] with N hN
  have hN' : ‖a‖ + 2 ≤ (N : ℝ) := by
    have := Nat.le_ceil ‖a‖
    have : ((⌈‖a‖⌉₊ + 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    push_cast at this
    linarith
  set c : ℝ := -(N : ℝ) - 1 / 2
  have hρa : 1 ≤ |a.re + c| := by
    have := re_le_norm a
    rw [abs_of_neg (by simp only [c]; linarith)]
    simp only [c]
    linarith
  have hb := norm_integrand_line_le (z := z) m one_pos le_rfl hρa (by norm_num : (0 : ℝ) < 1 / 2)
    (by rw [abs_sin_half_line]) (c := c)
  refine (norm_integral_le_of_norm_le (hg.const_mul _) (Eventually.of_forall hb)).trans ?_
  rw [integral_const_mul]
  have hc : |c| = (N : ℝ) + 1 / 2 := by
    simp only [c]
    rw [abs_of_neg (by linarith)]
    ring
  have : 0 ≤ ∫ y, g y := integral_nonneg fun y => by positivity
  have hk : (1⁻¹ * (1 + ‖a‖ + |c|)) ^ k ≤ A ^ k * (1 + ((N : ℝ) + 1 / 2)) ^ k := by
    rw [← mul_pow, inv_one, one_mul, hc]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    simp only [A]
    nlinarith [norm_nonneg a]
  have he : Real.exp (Real.log ‖z‖ * c) = Real.exp (-(Real.log ‖z‖ * ((N : ℝ) + 1 / 2))) := by
    simp only [c]
    ring_nf
  simp only [Function.comp_apply]
  rw [he]
  calc π * Real.exp (-(Real.log ‖z‖ * ((N : ℝ) + 1 / 2))) * (1⁻¹ * (1 + ‖a‖ + |c|)) ^ k /
        (1 / 2) * ∫ y, g y
      ≤ π * Real.exp (-(Real.log ‖z‖ * ((N : ℝ) + 1 / 2))) *
        (A ^ k * (1 + ((N : ℝ) + 1 / 2)) ^ k) / (1 / 2) * ∫ y, g y := by gcongr
    _ = _ := by ring

/-- The terms of the series of DLMF 25.14.9. -/
@[expose]
def term (z a : ℂ) (m : ℤ) (n : ℕ) : ℂ := (-z) ^ (-((n + 1 : ℕ) : ℤ)) / (a - (n + 1 : ℕ)) ^ m

/-- The poles crossed when moving the line to `Re t = -N - 1/2`. -/
@[expose]
def poles (a : ℂ) (m : ℤ) (N : ℕ) : Finset ℂ :=
  (Finset.range N).image (fun n : ℕ => -((n : ℂ) + 1)) ∪ (if 1 ≤ m then {-a} else ∅)

/-- The sum of the residues at the crossed poles. -/
private theorem sum_residue_poles {z a : ℂ} (hz : z ≠ 0) {m : ℤ}
    (ha : 1 ≤ m → ∀ k : ℤ, a ≠ k) (N : ℕ) :
    ∑ p ∈ poles a m N, TauCeti.Contour.residue (integrand z a m) p =
      -∑ n ∈ Finset.range N, term z a m n + logSum z a m := by
  have hinj : Set.InjOn (fun n : ℕ => -((n : ℂ) + 1)) (Finset.range N : Set ℕ) :=
    fun i _ j _ h => by simpa using h
  have hdisj : Disjoint ((Finset.range N).image (fun n : ℕ => -((n : ℂ) + 1)))
      (if 1 ≤ m then {-a} else ∅) := by
    split_ifs with hm
    · refine Finset.disjoint_singleton_right.mpr fun h => ?_
      obtain ⟨n, -, hn⟩ := Finset.mem_image.mp h
      exact ha hm (n + 1) (by push_cast; linear_combination hn)
    · exact Finset.disjoint_empty_right _
  rw [poles, Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_neg_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun n _ => residue_integrand_neg_nat hz ha n
  · split_ifs with hm
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, m = ((k + 1 : ℕ) : ℤ) := ⟨(m - 1).toNat, by omega⟩
      subst hk
      rw [Finset.sum_singleton, residue_integrand_neg_a hz (ha hm)]
    · rw [Finset.sum_empty, logSum, show m.toNat = 0 by omega, Finset.sum_range_zero, mul_zero]

/-- The crossed poles lie strictly between the two lines. -/
theorem re_mem_of_mem_poles {a : ℂ} {m : ℤ} {σ : ℝ} (hσ0 : -1 < σ) (haσ : 0 < a.re + σ)
    {N : ℕ} (hN : ‖a‖ + 2 ≤ N) {p : ℂ} (hp : p ∈ poles a m N) :
    (-(N : ℝ) - 1 / 2) < p.re ∧ p.re < σ := by
  have hare := re_le_norm a
  rcases Finset.mem_union.mp hp with hp | hp
  · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp
    have : (n : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.mp hn
    simp only [neg_re, add_re, natCast_re, one_re]
    constructor <;> linarith
  · split_ifs at hp with hm
    · rw [Finset.mem_singleton.mp hp, neg_re]
      constructor <;> linarith
    · simp at hp

/-- The integrand is holomorphic on the closed strip off the crossed poles. -/
theorem differentiableOn_integrand_strip {z a : ℂ} {m : ℤ} {σ : ℝ} (hσ1 : σ < 0) (N : ℕ) :
    DifferentiableOn ℂ (integrand z a m) (re ⁻¹' Icc (-(N : ℝ) - 1 / 2) σ \ poles a m N) := by
  intro t ⟨ht, htP⟩
  refine (differentiableAt_integrand (fun hm h => htP ?_)
    fun k hk => htP ?_).differentiableWithinAt
  · refine Finset.mem_union_right _ ?_
    rw [ite_eq_left_iff.mpr (fun h => absurd hm h), Finset.mem_singleton]
    linear_combination h
  · have h1 := congrArg Complex.re hk
    simp only [intCast_re] at h1
    rw [Set.mem_preimage, h1, Set.mem_Icc] at ht
    have h4 : (-(N : ℤ) - 1 : ℤ) < k := by
      exact_mod_cast (show ((-(N : ℤ) - 1 : ℤ) : ℝ) < k by push_cast; linarith [ht.1])
    have h5 : k < 0 := by exact_mod_cast (show (k : ℝ) < 0 by linarith [ht.2])
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = -((j : ℤ) + 1) := ⟨(-k - 1).toNat, by omega⟩
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), ?_⟩)
    rw [hk]
    push_cast
    ring

/-- Moving the line from `Re t = σ` to `Re t = -N - 1/2`. -/
private theorem integral_sub_integral_eq {z a : ℂ} (hz : z ∈ slitPlane) (hz1 : 1 < ‖z‖) {m : ℤ}
    (ha : 1 ≤ m → ∀ k : ℤ, a ≠ k) {σ : ℝ} (hσ0 : -1 < σ) (hσ1 : σ < 0) (haσ : 0 < a.re + σ)
    {N : ℕ} (hN : ‖a‖ + 2 ≤ N) :
    (∫ y : ℝ, integrand z a m (σ + y * I)) -
        ∫ y : ℝ, integrand z a m (((-(N : ℝ) - 1 / 2 : ℝ) : ℂ) + y * I) =
      2 * (π : ℂ) * (-∑ n ∈ Finset.range N, term z a m n + logSum z a m) := by
  have hare := re_le_norm a
  rw [← sum_residue_poles (slitPlane_ne_zero hz) ha N]
  refine integral_vertical_sub_eq_two_pi_mul_sum_residue (by linarith) _
    (fun p hp => re_mem_of_mem_poles hσ0 haσ hN hp) (differentiableOn_integrand_strip hσ1 N)
    (fun p _ => meromorphicAt_integrand z a m p) ?_ ?_
    (tendsto_integral_horizontal hz hz1.le m hσ1.le (by linarith) tendsto_abs_atTop_atTop)
    (tendsto_integral_horizontal hz hz1.le m hσ1.le (by linarith) tendsto_abs_atBot_atTop)
  · refine integrable_integrand_line hz m (fun h => ?_) (fun h => by linarith)
    have := abs_sin_half_line N
    rw [h, abs_zero] at this
    exact zero_ne_one this
  · refine integrable_integrand_line hz m ?_ haσ.ne'
    exact (Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])).ne

/-- The series of DLMF 25.14.9 converges absolutely for `|z| > 1`. -/
theorem summable_term {z : ℂ} (hz1 : 1 < ‖z‖) (a : ℂ) (m : ℤ) : Summable (term z a m) := by
  set k := m.natAbs
  set r : ℝ := ‖z‖⁻¹
  have hr0 : 0 ≤ r := by positivity
  have hr1 : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hr0]
    exact inv_lt_one_of_one_lt₀ hz1
  have hg : Summable fun n : ℕ => (2 + ‖a‖) ^ k * (((n + 1 : ℕ) : ℝ) ^ k * r ^ (n + 1)) :=
    ((summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ k * r ^ n) 1).mpr
      (summable_pow_mul_geometric_of_norm_lt_one k hr1)).mul_left _
  refine Summable.of_norm_bounded_eventually_nat hg ?_
  filter_upwards [eventually_ge_atTop ⌈‖a‖⌉₊] with n hn
  have hn' : ‖a‖ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hn1 : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
    rw [show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast
    ring
  have hρ : 1 ≤ ‖a - ((n : ℂ) + 1)‖ := by
    have := norm_sub_norm_le ((n : ℂ) + 1) a
    rw [norm_sub_rev, hn1] at this
    linarith
  have hb := norm_zpow_neg_le one_pos le_rfl hρ m
  have hle : ‖a - ((n : ℂ) + 1)‖ ≤ ‖a‖ + (n + 1) := (norm_sub_le _ _).trans (by rw [hn1])
  rw [term, div_eq_mul_inv, ← zpow_neg, norm_mul, norm_zpow, norm_neg, zpow_neg, zpow_natCast,
    ← inv_pow]
  push_cast
  calc ‖z‖⁻¹ ^ (n + 1) * ‖(a - ((n : ℂ) + 1)) ^ (-m)‖
      ≤ r ^ (n + 1) * ((1⁻¹ * (1 + ‖a - ((n : ℂ) + 1)‖)) ^ k) := by gcongr
    _ ≤ r ^ (n + 1) * ((2 + ‖a‖) ^ k * ((n : ℝ) + 1) ^ k) := by
      gcongr
      rw [← mul_pow, inv_one, one_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      nlinarith [norm_nonneg a]
    _ = _ := by ring

/-- DLMF 25.14.9 for `Re a > 0`. -/
theorem hasSum_term_of_re_pos {z a : ℂ} (hz : z ∈ slitPlane) (hz1 : 1 < ‖z‖) (ha0 : 0 < a.re)
    {m : ℤ} (ha : 1 ≤ m → ∀ k : ℤ, a ≠ k) :
    HasSum (term z a m) (logSum z a m - lerchPhi (-z) m a) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  set σ : ℝ := max (-a.re) (-1) / 2
  have hm1 : -1 ≤ max (-a.re) (-1) := le_max_right _ _
  have hm2 : -a.re ≤ max (-a.re) (-1) := le_max_left _ _
  have hm3 : max (-a.re) (-1) < 0 := max_lt (by linarith) (by norm_num)
  have hσ0 : -1 < σ := by simp only [σ]; linarith
  have hσ1 : σ < 0 := by simp only [σ]; linarith
  have haσ : 0 < a.re + σ := by simp only [σ]; linarith
  have hΦ : lerchPhi (-z) m a = 1 / (2 * π) * ∫ y : ℝ, integrand z a m (σ + y * I) := by
    rw [LerchBarnes.lerchPhi_neg_eq_integral hz hσ0 hσ1 haσ]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun y => kernel_eq_integrand hz0 a m _)
  have hpi : (2 * π : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hlim := (tendsto_integral_line hz hz1 (a := a) m).const_mul (1 / (2 * π : ℂ))
  rw [mul_zero] at hlim
  have ht := (tendsto_const_nhds (x := logSum z a m - lerchPhi (-z) m a)).add hlim
  rw [add_zero] at ht
  refine ((summable_term hz1 a m).hasSum_iff_tendsto_nat).mpr (ht.congr' ?_)
  filter_upwards [eventually_ge_atTop (⌈‖a‖⌉₊ + 2)] with N hN
  have hN' : ‖a‖ + 2 ≤ (N : ℝ) := by
    have := Nat.le_ceil ‖a‖
    have : ((⌈‖a‖⌉₊ + 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    push_cast at this
    linarith
  have h := integral_sub_integral_eq hz hz1 ha hσ0 hσ1 haσ hN'
  rw [hΦ]
  calc logSum z a m - 1 / (2 * π) * (∫ y : ℝ, integrand z a m (σ + y * I)) +
        1 / (2 * π) * ∫ y : ℝ, integrand z a m (((-(N : ℝ) - 1 / 2 : ℝ) : ℂ) + y * I)
      = logSum z a m - 1 / (2 * π) * ((∫ y : ℝ, integrand z a m (σ + y * I)) -
        ∫ y : ℝ, integrand z a m (((-(N : ℝ) - 1 / 2 : ℝ) : ℂ) + y * I)) := by ring
    _ = _ := by
      rw [h, ← mul_assoc, one_div, inv_mul_cancel₀ hpi, one_mul]
      ring

/-- `sin(x - Kπ) = (-1)^K sin x`. -/
theorem sin_sub_nat_mul_pi (x : ℂ) (K : ℕ) :
    Complex.sin (x - K * π) = (-1) ^ K * Complex.sin x := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show x - ((K + 1 : ℕ) : ℂ) * π = (x - K * π) - π by push_cast; ring, Complex.sin_sub_pi,
      ih]
    ring

/-- The logarithmic sum under `a ↦ a + K`. -/
theorem logSum_add_nat {z : ℂ} (hz : z ≠ 0) (a : ℂ) (m : ℤ) (K : ℕ) :
    (-z) ^ K * logSum z (a + K) m = logSum z a m := by
  have hf : (fun t : ℂ => 1 / Complex.sin (π * (t - (a + K)))) =
      fun t => 1 / Complex.sin (π * (t - a)) * (-1) ^ K := by
    funext t
    rw [show (π : ℂ) * (t - (a + K)) = π * (t - a) - K * π by ring, sin_sub_nat_mul_pi]
    rw [one_div, mul_inv, ← inv_pow, inv_neg, inv_one, one_div]
    ring
  have hcp : z ^ (a + K) = z ^ a * z ^ K := by rw [cpow_add _ _ hz, cpow_natCast]
  have hzK : z ^ K ≠ 0 := pow_ne_zero _ hz
  have hzK' : (-z) ^ K = (-1) ^ K * z ^ K := neg_pow z K
  have h1 : ((-1 : ℂ) ^ K) * ((-1) ^ K) = 1 := by rw [← mul_pow]; norm_num
  simp only [logSum, hf, iteratedDeriv_mul_const_field, hcp]
  rw [hzK', Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hza : z ^ a ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hz)
  have h2 : ((-1 : ℂ) ^ K) ^ 2 = 1 := by rw [sq, h1]
  field_simp
  rw [h2, one_mul]

/-- The terms under `a ↦ a + K`, shifted by `K`. -/
theorem term_add_nat {z : ℂ} (hz : z ≠ 0) (a : ℂ) (m : ℤ) (K n : ℕ) :
    (-z) ^ K * term z (a + K) m (n + K) = term z a m n := by
  have hw : -z ≠ 0 := neg_ne_zero.mpr hz
  rw [term, term, ← zpow_natCast (-z) K, mul_div_assoc', ← zpow_add₀ hw,
    show ((K : ℤ) + -((n + K + 1 : ℕ) : ℤ)) = -((n + 1 : ℕ) : ℤ) by push_cast; ring]
  congr 2
  push_cast
  ring

/-- The first `K` terms under `a ↦ a + K` are the first `K` terms of Lerch's series. -/
theorem sum_term_add_nat {z : ℂ} (hz : z ≠ 0) (a : ℂ) (m : ℤ) (K : ℕ) :
    (-z) ^ K * ∑ i ∈ Finset.range K, term z (a + K) m i =
      ∑ n ∈ Finset.range K, (-z) ^ n / (a + n) ^ (m : ℂ) := by
  have hw : -z ≠ 0 := neg_ne_zero.mpr hz
  rw [Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < K := Finset.mem_range.mp hj
  rw [term, cpow_intCast, ← zpow_natCast (-z) K, mul_div_assoc', ← zpow_add₀ hw,
    show ((K : ℤ) + -((K - 1 - j + 1 : ℕ) : ℤ)) = (j : ℤ) by omega, zpow_natCast]
  congr 2
  rw [show K - 1 - j + 1 = K - j by omega]
  push_cast [Nat.cast_sub hj'.le]
  ring

/-- **DLMF 25.14.9** in the form with `term` and `logSum`. -/
theorem hasSum_term {z a : ℂ} (hz : z ∈ slitPlane) (hz1 : 1 < ‖z‖) {m : ℤ}
    (ha : 1 ≤ m → ∀ k : ℤ, a ≠ k) :
    HasSum (term z a m) (logSum z a m - lerchPhi (-z) m a) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  set K : ℕ := ⌈-a.re⌉₊ + 1
  have hK : 0 < (a + K).re := by
    have := Nat.le_ceil (-a.re)
    simp only [add_re, natCast_re, K]
    push_cast
    linarith
  have ha' : 1 ≤ m → ∀ k : ℤ, a + K ≠ k := fun hm k h =>
    ha hm (k - K) (by push_cast; linear_combination h)
  have H := (hasSum_nat_add_iff' K).mpr (hasSum_term_of_re_pos hz hz1 hK ha')
  have H2 := H.mul_left ((-z) ^ K)
  simp only [term_add_nat hz0] at H2
  have hadm : LerchParamAdmissible m a := by
    refine ⟨fun h => absurd rfl (h m), fun ⟨n, hn⟩ j hj => ha ?_ (-j) (by push_cast; exact hj)⟩
    have : m = n + 1 := by exact_mod_cast hn
    omega
  have hmem : -z ∈ slitOne := by
    rcases hz with h | h
    · exact Or.inr (by simp only [neg_re]; linarith)
    · exact Or.inl (by simpa using h)
  convert H2 using 1
  rw [mul_sub, mul_sub, sum_term_add_nat hz0, logSum_add_nat hz0,
    lerchPhi_eq_add_nat_of_mem_slitOne hadm hmem K]
  ring

end LerchLarge

/-- **Large-`z` expansion for integer order** (DLMF 25.14.9): for integer `m`, `|ph z| < π` and
`|z| > 1`,
`Φ(-z, m, a) = -(π/z^a) ∑_{n=0}^{m-1} bₙ (ln z)^{m-n-1}/Γ(m-n) - ∑_{n≥1} (-z)^{-n}/(a-n)^m`,
`bₙ` the Taylor coefficients of `csc(π(t - a))` at `t = 0`; the first sum is empty for `m ≤ 0`; for
`m ≥ 1` also `a ≠ 0, ±1, ±2, …`. -/
@[dlmf 25.14.E9]
theorem hasSum_lerchPhi_neg_large {m : ℤ} {z a : ℂ} (hz : z ∈ slitPlane) (hz1 : 1 < ‖z‖)
    (ha : 1 ≤ m → ∀ k : ℤ, a ≠ k) :
    HasSum (fun n : ℕ => (-z) ^ (-((n + 1 : ℕ) : ℤ)) / (a - (n + 1 : ℕ)) ^ m)
      (-(π : ℂ) / z ^ a * ∑ n ∈ Finset.range m.toNat,
          iteratedDeriv n (fun t : ℂ => 1 / Complex.sin (π * (t - a))) 0 / n ! *
            Complex.log z ^ (m.toNat - n - 1) / Gamma (m - n) -
        lerchPhi (-z) m a) :=
  LerchLarge.hasSum_term hz hz1 ha

end DLMF.Zeta

end
