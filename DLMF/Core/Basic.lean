/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMFMathlib.Analysis.Complex.SegmentPrimitive
public import Mathlib.Algebra.ContinuedFractions.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Shared conventions for convergence, primitives and branches

This file fixes the conventions shared by the special-function areas: improper integrals,
principal values, straight-segment primitives, sector filters, finite continued fractions,
ordered zeros and successively extracted asymptotic coefficients. The declarations live in the
namespace `DLMF.Core`; files that use them `open DLMF.Core`.

## Main definitions

* `HasIntegralAtTop`, `HasIntegralAtBot`, `HasIntegralWholeLine`: improper integrals on
  half-lines and on the whole line, including convergence.
* `improperAtTop`, `improperAtBot`: the values of convergent tails.
* `HasPrincipalValueIoi`, `principalValueIoi`: a symmetric principal value at an interior point
  of a half-line, and its value.
* `segmentIntegral`, `primitive`: integrals along straight complex segments and the primitive
  based at zero of an entire integrand.
* `sector`, `logSector`, `logSectorFilter`: uniform approach to infinity in a closed sector, on
  the principal sheet and on the logarithmic plane.
* `continuedFractionContinuants`, `continuedFractionTail`, `HasContinuedFraction`: finite continued
  fractions and their convergence.
* `oddProduct`: the odd product `1·3···(2n+1)`, equal to `Nat.doubleFactorial (2n+1)`
  (`oddProduct_eq_doubleFactorial`).
* `orderedZero`: a zero selected by the number of strictly closer zeros.
* `asymptoticCoeff`: coefficients extracted successively by limits at positive infinity.

## Main results

* `primitive_eq_sub`, `segmentIntegral_eq_sub`: an entire antiderivative evaluates segment
  integrals.
* `hasDerivAt_primitive`, `differentiable_primitive`: primitives of entire functions are
  entire, with the expected derivative.
* `primitive_dslope_zero`, `hasDerivAt_primitive_div_self`: primitives of `F t / t` with `F`
  entire and `F 0 = 0`.
* `hasSum_primitive_monomials`: a globally convergent monomial series may be integrated term by
  term along a straight segment.
* `primitive_ofReal`: the segment convention agrees with interval integration on the real axis.

## Implementation notes

Improper integrals assert integrability on all finite truncations and convergence of their
integrals. Logarithmic coordinates retain
continuation across cuts. Continued fractions assert convergence of finite truncations, rather
than an equality to a totalized infinite expression. Existence of an ordered zero, and of the
limits defining `asymptoticCoeff`, must be established by separate theorems.
-/

public noncomputable section

open Complex Filter Set MeasureTheory
open scoped Real Topology

namespace DLMF.Core

/-- `HasIntegralAtTop f a v`: the improper integral `∫_a^∞ f(t) dt` converges to `v`, that is,
`f` is interval integrable on every `[a, R]` with `R ≥ a` and `∫_a^R f → v` as `R → ∞`. -/
@[expose]
def HasIntegralAtTop (f : ℝ → ℂ) (a : ℝ) (v : ℂ) : Prop :=
  (∀ R ≥ a, IntervalIntegrable f volume a R) ∧
    Tendsto (fun R => ∫ t in a..R, f t) atTop (𝓝 v)

/-- The defining conditions of a convergent improper integral on `[a, ∞)`. -/
theorem hasIntegralAtTop_iff {f : ℝ → ℂ} {a : ℝ} {v : ℂ} :
    HasIntegralAtTop f a v ↔ (∀ R ≥ a, IntervalIntegrable f volume a R) ∧
      Tendsto (fun R => ∫ t in a..R, f t) atTop (𝓝 v) := Iff.rfl

/-- `HasIntegralAtBot f a v`: the improper integral `∫_{-∞}^a f(t) dt` converges to `v`, that is,
`f` is interval integrable on every `[R, a]` with `R ≤ a` and `∫_R^a f → v` as `R → -∞`. -/
@[expose]
def HasIntegralAtBot (f : ℝ → ℂ) (a : ℝ) (v : ℂ) : Prop :=
  (∀ R ≤ a, IntervalIntegrable f volume R a) ∧
    Tendsto (fun R => ∫ t in R..a, f t) atBot (𝓝 v)

/-- The defining conditions of a convergent improper integral on `(-∞, a]`. -/
theorem hasIntegralAtBot_iff {f : ℝ → ℂ} {a : ℝ} {v : ℂ} :
    HasIntegralAtBot f a v ↔ (∀ R ≤ a, IntervalIntegrable f volume R a) ∧
      Tendsto (fun R => ∫ t in R..a, f t) atBot (𝓝 v) := Iff.rfl

/-- Finite truncations of a convergent improper integral on a right half-line are integrable. -/
theorem HasIntegralAtTop.intervalIntegrable {f : ℝ → ℂ} {a R : ℝ} {v : ℂ}
    (h : HasIntegralAtTop f a v) (hR : a ≤ R) : IntervalIntegrable f volume a R :=
  h.1 R hR

/-- The limit of the finite truncations of a convergent right tail. -/
theorem HasIntegralAtTop.tendsto {f : ℝ → ℂ} {a : ℝ} {v : ℂ}
    (h : HasIntegralAtTop f a v) : Tendsto (fun R => ∫ t in a..R, f t) atTop (𝓝 v) :=
  h.2

/-- Finite truncations of a convergent improper integral on a left half-line are integrable. -/
theorem HasIntegralAtBot.intervalIntegrable {f : ℝ → ℂ} {a R : ℝ} {v : ℂ}
    (h : HasIntegralAtBot f a v) (hR : R ≤ a) : IntervalIntegrable f volume R a :=
  h.1 R hR

/-- The limit of the finite truncations of a convergent left tail. -/
theorem HasIntegralAtBot.tendsto {f : ℝ → ℂ} {a : ℝ} {v : ℂ}
    (h : HasIntegralAtBot f a v) : Tendsto (fun R => ∫ t in R..a, f t) atBot (𝓝 v) :=
  h.2

/-- An absolutely integrable right tail has the corresponding improper integral. -/
theorem hasIntegralAtTop_of_integrableOn {f : ℝ → ℂ} {a : ℝ}
    (h : IntegrableOn f (Ioi a)) : HasIntegralAtTop f a (∫ t in Ioi a, f t) :=
  ⟨fun _ hR => (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).2
      (h.mono_set Ioc_subset_Ioi_self),
    intervalIntegral_tendsto_integral_Ioi a h tendsto_id⟩

/-- An absolutely integrable left tail has the corresponding improper integral. -/
theorem hasIntegralAtBot_of_integrableOn {f : ℝ → ℂ} {a : ℝ}
    (h : IntegrableOn f (Iic a)) : HasIntegralAtBot f a (∫ t in Iic a, f t) :=
  ⟨fun _ hR => (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).2
      (h.mono_set Ioc_subset_Iic_self),
    intervalIntegral_tendsto_integral_Iic a h tendsto_id⟩

/-- `HasIntegralWholeLine f v`: both tails `∫_{-∞}^0 f` and `∫_0^∞ f` converge as improper
integrals, with values `u` and `w` such that `u + w = v`. -/
@[expose]
def HasIntegralWholeLine (f : ℝ → ℂ) (v : ℂ) : Prop :=
  ∃ u w, HasIntegralAtBot f 0 u ∧ HasIntegralAtTop f 0 w ∧ u + w = v

/-- The defining condition of a convergent improper integral over `ℝ`. -/
theorem hasIntegralWholeLine_iff {f : ℝ → ℂ} {v : ℂ} :
    HasIntegralWholeLine f v ↔
      ∃ u w, HasIntegralAtBot f 0 u ∧ HasIntegralAtTop f 0 w ∧ u + w = v := Iff.rfl

/-- An absolutely integrable function has a convergent improper integral on the whole line. -/
theorem hasIntegralWholeLine_of_integrable {f : ℝ → ℂ} (h : Integrable f) :
    HasIntegralWholeLine f (∫ t, f t) :=
  ⟨_, _, hasIntegralAtBot_of_integrableOn h.integrableOn,
    hasIntegralAtTop_of_integrableOn h.integrableOn,
    intervalIntegral.integral_Iic_add_Ioi h.integrableOn h.integrableOn⟩

/-- The value `lim_{R → ∞} ∫_a^R f(t) dt` of a right tail, as `limUnder`; it is a junk value
unless the limit exists, so convergence is always asserted separately
(`HasIntegralAtTop.limUnder_eq`). -/
@[expose]
def improperAtTop (f : ℝ → ℂ) (a : ℝ) : ℂ :=
  limUnder atTop (fun R => ∫ t in a..R, f t)

/-- `improperAtTop f a` is the limit of the truncated integrals `∫_a^R f`. -/
theorem improperAtTop_def (f : ℝ → ℂ) (a : ℝ) :
    improperAtTop f a = limUnder atTop (fun R => ∫ t in a..R, f t) := rfl

/-- A convergent right tail evaluates to its improper integral. -/
theorem HasIntegralAtTop.limUnder_eq {f : ℝ → ℂ} {a : ℝ} {v : ℂ}
    (h : HasIntegralAtTop f a v) : improperAtTop f a = v :=
  h.tendsto.limUnder_eq

/-- The value `lim_{R → -∞} ∫_R^b f(t) dt` of a left tail, as `limUnder`; it is a junk value
unless the limit exists, so convergence is always asserted separately
(`HasIntegralAtBot.limUnder_eq`). -/
@[expose]
def improperAtBot (f : ℝ → ℂ) (b : ℝ) : ℂ :=
  limUnder atBot (fun R : ℝ => ∫ t in R..b, f t)

/-- `improperAtBot f b` is the limit of the truncated integrals `∫_R^b f`. -/
theorem improperAtBot_def (f : ℝ → ℂ) (b : ℝ) :
    improperAtBot f b = limUnder atBot (fun R : ℝ => ∫ t in R..b, f t) := rfl

/-- A convergent left tail evaluates to its improper integral. -/
theorem HasIntegralAtBot.limUnder_eq {f : ℝ → ℂ} {b : ℝ} {v : ℂ}
    (h : HasIntegralAtBot f b v) : improperAtBot f b = v :=
  h.tendsto.limUnder_eq

/-- `HasPrincipalValueIoi f a c v`: for `a < c`, the Cauchy principal value
`PV ∫_a^∞ f(t) dt = lim_{ε → 0+} (∫_a^{c-ε} f + ∫_{c+ε}^∞ f)` of an integrand singular at `c`
equals `v`; the left truncations are interval integrable and every right tail converges. -/
@[expose]
def HasPrincipalValueIoi (f : ℝ → ℂ) (a c : ℝ) (v : ℂ) : Prop :=
  a < c ∧
  (∀ ε ∈ Ioo 0 (c - a), IntervalIntegrable f volume a (c - ε)) ∧
  (∀ ε > 0, HasIntegralAtTop f (c + ε) (improperAtTop f (c + ε))) ∧
  Tendsto (fun ε : ℝ => (∫ t in a..c - ε, f t) + improperAtTop f (c + ε))
    (𝓝[>] (0 : ℝ)) (𝓝 v)

/-- The defining conditions of a principal value on `[a, ∞)` at the interior point `c`. -/
theorem hasPrincipalValueIoi_iff {f : ℝ → ℂ} {a c : ℝ} {v : ℂ} :
    HasPrincipalValueIoi f a c v ↔ a < c ∧
      (∀ ε ∈ Ioo 0 (c - a), IntervalIntegrable f volume a (c - ε)) ∧
      (∀ ε > 0, HasIntegralAtTop f (c + ε) (improperAtTop f (c + ε))) ∧
      Tendsto (fun ε : ℝ => (∫ t in a..c - ε, f t) + improperAtTop f (c + ε))
        (𝓝[>] (0 : ℝ)) (𝓝 v) := Iff.rfl

/-- The value `lim_{ε → 0+} (∫_a^{c-ε} f + ∫_{c+ε}^∞ f)` of a symmetric principal value on
`[a, ∞)` at `c`, as `limUnder`, with the right tails taken as improper integrals
(`improperAtTop`). It is a junk value unless the limit exists; convergence is asserted by
`HasPrincipalValueIoi` (`HasPrincipalValueIoi.principalValueIoi_eq`). -/
@[expose]
def principalValueIoi (f : ℝ → ℂ) (a c : ℝ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun ε => (∫ t in a..c - ε, f t) + improperAtTop f (c + ε))

/-- The defining formula of `principalValueIoi`. -/
theorem principalValueIoi_def (f : ℝ → ℂ) (a c : ℝ) :
    principalValueIoi f a c = limUnder (𝓝[>] (0 : ℝ))
      (fun ε => (∫ t in a..c - ε, f t) + improperAtTop f (c + ε)) := rfl

/-- A convergent principal value evaluates to its value. -/
theorem HasPrincipalValueIoi.principalValueIoi_eq {f : ℝ → ℂ} {a c : ℝ} {v : ℂ}
    (h : HasPrincipalValueIoi f a c v) : principalValueIoi f a c = v :=
  h.2.2.2.limUnder_eq

/-- The integral `∫_{[a, b]} f(z) dz = (b - a) ∫_0^1 f(a + t(b - a)) dt` along the straight
segment from `a` to `b`. -/
@[expose]
def segmentIntegral (f : ℂ → ℂ) (a b : ℂ) : ℂ :=
  (b - a) * ∫ t : ℝ in 0..1, f (a + t * (b - a))

/-- The segment integral is the parametrized integral over `[0, 1]`. -/
theorem segmentIntegral_def (f : ℂ → ℂ) (a b : ℂ) :
    segmentIntegral f a b = (b - a) * ∫ t : ℝ in 0..1, f (a + t * (b - a)) := rfl

/-- The primitive `z ↦ ∫_{[0, z]} f(w) dw` based at `0`, integrating along straight segments;
for entire `f` it is the antiderivative vanishing at `0`. -/
@[expose]
def primitive (f : ℂ → ℂ) (z : ℂ) : ℂ := segmentIntegral f 0 z

/-- The primitive is the segment integral from `0`. -/
theorem primitive_def (f : ℂ → ℂ) (z : ℂ) : primitive f z = segmentIntegral f 0 z := rfl

/-- The straight-segment primitive equals any entire antiderivative minus its base value. -/
theorem primitive_eq_sub {f g : ℂ → ℂ}
    (hg : ∀ z, HasDerivAt g (f z) z) (z : ℂ) :
    primitive f z = g z - g 0 := by
  simpa [primitive, segmentIntegral] using Complex.mul_integral_comp_mul_eq_sub hg z

/-- An entire antiderivative evaluates the integral on any straight segment. -/
theorem segmentIntegral_eq_sub {f g : ℂ → ℂ}
    (hg : ∀ z, HasDerivAt g (f z) z) (a b : ℂ) :
    segmentIntegral f a b = g b - g a := by
  have hd (w : ℂ) : HasDerivAt (fun u => g (a + u)) (f (a + w)) w := by
    convert! (hg (a + w)).comp w ((hasDerivAt_id w).const_add a) using 1
    simp
  have h := Complex.mul_integral_comp_mul_eq_sub (f := fun w => f (a + w)) hd (b - a)
  simpa [segmentIntegral] using h

/-- A globally convergent complex monomial series may be integrated along a straight segment.
Its norm summability on every real radius follows from the global `HasSum` hypothesis. -/
theorem hasSum_primitive_monomials {f : ℂ → ℂ} (c : ℕ → ℂ) (d : ℕ → ℕ)
    (hs : ∀ z, HasSum (fun n => c n * z ^ (d n)) (f z)) (z : ℂ) :
    HasSum (fun n => c n * z ^ (d n + 1) / (d n + 1 : ℂ)) (primitive f z) := by
  have hb (R : ℝ) (hR : 0 ≤ R) : Summable (fun n => ‖c n‖ * R ^ d n) := by
    simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR] using
      (hs (R : ℂ)).summable.norm
  let F : ℕ → ℝ → ℂ := fun n t => c n * ((t : ℂ) * z) ^ (d n)
  let B : ℕ → ℝ → ℝ := fun n _ => ‖c n‖ * ‖z‖ ^ (d n)
  have hF (n : ℕ) : Continuous (F n) := by dsimp [F]; fun_prop
  have hi := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0)
    (b := 1) B
    (fun n => (hF n).aestronglyMeasurable)
    (fun n => ae_of_all _ fun t ht => by
      have ht' : t ∈ Ioc (0 : ℝ) 1 := by simpa using ht
      have ht1 : ‖(t : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht'.1]; exact ht'.2
      simp only [F, B, norm_mul, norm_pow]
      calc
        ‖c n‖ * (‖(t : ℂ)‖ * ‖z‖) ^ (d n) ≤ ‖c n‖ * (1 * ‖z‖) ^ (d n) := by gcongr
        _ = _ := by rw [one_mul])
    (ae_of_all _ fun _ _ => hb ‖z‖ (norm_nonneg _))
    (by dsimp only [B]; exact intervalIntegrable_const)
    (ae_of_all _ fun t _ => hs ((t : ℂ) * z))
  have hp (m : ℕ) : (∫ t : ℝ in 0..1, (t : ℂ) ^ m) = 1 / (m + 1 : ℂ) := by
    simp_rw [← Complex.ofReal_pow]
    rw [intervalIntegral.integral_ofReal, integral_pow]
    norm_num
  have he (n : ℕ) :
      z * (∫ t : ℝ in 0..1, F n t) = c n * z ^ (d n + 1) / (d n + 1 : ℂ) := by
    simp only [F, mul_pow]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, hp, pow_succ]
    ring
  have h := hi.mul_left z
  simp_rw [he] at h
  simpa [primitive, segmentIntegral] using h

/-- Entire integrands have the expected derivative under the straight-segment convention. -/
theorem hasDerivAt_primitive {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    HasDerivAt (primitive f) (f z) z := by
  have he : primitive f = fun w => w * (∫ t : ℝ in 0..1, f (t * w)) := by
    funext w
    simp [primitive, segmentIntegral]
  rw [he]
  exact Complex.hasDerivAt_mul_integral_comp_mul hf z

/-- Straight-segment primitives of entire functions are entire. -/
theorem differentiable_primitive {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (primitive f) := fun z => (hasDerivAt_primitive hf z).differentiableAt

/-- Filling in a removable quotient at the origin does not change a segment integral. -/
theorem primitive_dslope_zero {f : ℂ → ℂ} (hf0 : f 0 = 0) (z : ℂ) :
    primitive (dslope f 0) z = primitive (fun t => f t / t) z := by
  by_cases hz : z = 0
  · subst z; simp [primitive, segmentIntegral]
  simp only [primitive, segmentIntegral, sub_zero, zero_add]
  congr 1
  apply intervalIntegral.integral_congr_ae
  have hne : ∀ᵐ t : ℝ, t ≠ 0 := by simp [MeasureTheory.ae_iff]
  filter_upwards [hne] with t ht _
  rw [dslope_of_ne _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) hz), slope_def_field, hf0]
  simp

/-- A segment primitive of `F t / t`, with `F` entire and `F 0 = 0`, differentiates to
`F z / z` away from the origin. -/
theorem hasDerivAt_primitive_div_self {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hF0 : F 0 = 0)
    {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (primitive (fun t => F t/t)) (F z/z) z := by
  have he : primitive (fun t => F t/t) = primitive (dslope F 0) :=
    funext fun w => (primitive_dslope_zero hF0 w).symm
  rw [he]
  have h := hasDerivAt_primitive (differentiable_dslope_entire hF 0) z
  rwa [dslope_of_ne _ hz, slope_def_field, hF0, sub_zero, sub_zero] at h

/-- The straight-segment convention agrees with interval integration on the real axis. -/
theorem primitive_ofReal (f : ℂ → ℂ) (x : ℝ) :
    primitive f x = ∫ t : ℝ in 0..x, f t := by
  have h := intervalIntegral.smul_integral_comp_mul_right (fun t : ℝ => f t) (a := 0) (b := 1) x
  simpa [primitive, segmentIntegral, Complex.real_smul] using h

/-- The based primitive vanishes at its base point. -/
@[simp] theorem primitive_zero (f : ℂ → ℂ) : primitive f 0 = 0 := by
  simp [primitive, segmentIntegral]

/-- The filter `sector α` of uniform approach to infinity in the closed principal sector
`|arg z| ≤ α`: `‖z‖ → ∞` with `z ≠ 0` and `|arg z| ≤ α`, where `arg` is Mathlib's principal
argument in `(-π, π]`. -/
@[expose]
def sector (α : ℝ) : Filter ℂ :=
  comap norm atTop ⊓ 𝓟 {z : ℂ | z ≠ 0 ∧ |arg z| ≤ α}

/-- The principal sector filter is `‖z‖ → ∞` restricted to `z ≠ 0`, `|arg z| ≤ α`. -/
theorem sector_def (α : ℝ) :
    sector α = comap norm atTop ⊓ 𝓟 {z : ℂ | z ≠ 0 ∧ |arg z| ≤ α} := rfl

/-- The filter `logSector α` on logarithmic coordinates `w = log z`: `Re w → ∞` (so
`|z| = e^{Re w} → ∞`) with `|Im w| ≤ α`. Unlike `sector`, it allows `α > π`, that is, sectors
that continue across the negative real axis onto further sheets. -/
@[expose]
def logSector (α : ℝ) : Filter ℂ :=
  comap (fun w : ℂ => Real.exp w.re) atTop ⊓ 𝓟 {w : ℂ | |w.im| ≤ α}

/-- The logarithmic sector filter is `e^{Re w} → ∞` restricted to `|Im w| ≤ α`. -/
theorem logSector_def (α : ℝ) :
    logSector α = comap (fun w : ℂ => Real.exp w.re) atTop ⊓ 𝓟 {w : ℂ | |w.im| ≤ α} := rfl

/-- The filter `|z| → ∞` with `θ₁ ≤ ℑ(ζ + c) ≤ θ₂` on the logarithmic plane (`z = e^ζ`); with
`c = Log(λ₂ - λ₁)` the condition is `θ₁ ≤ ph((λ₂ - λ₁) z) ≤ θ₂`. -/
@[expose]
def logSectorFilter (θ₁ θ₂ : ℝ) (c : ℂ) : Filter ℂ :=
  comap (fun ζ : ℂ => Real.exp ζ.re) atTop ⊓ 𝓟 {ζ : ℂ | θ₁ ≤ (ζ + c).im ∧ (ζ + c).im ≤ θ₂}

/-- The defining formula of `logSectorFilter`. -/
theorem logSectorFilter_def (θ₁ θ₂ : ℝ) (c : ℂ) :
    logSectorFilter θ₁ θ₂ c =
      comap (fun ζ : ℂ => Real.exp ζ.re) atTop ⊓ 𝓟 {ζ : ℂ | θ₁ ≤ (ζ + c).im ∧ (ζ + c).im ≤ θ₂} :=
  rfl

/-- `continuedFractionContinuants a b k n = (Aₙ, Bₙ, stopped)`: the numerator and denominator
continuants of the `n`-th convergent of the continued fraction
`a_k/(b_k + a_{k+1}/(b_{k+1} + ⋯))` started at index `k`, computed by Mathlib's
`GenContFract.nextConts` recurrence `A_{n+1} = b A_n + a A_{n-1}`, `B_{n+1} = b B_n + a B_{n-1}`.
Continuants avoid nested division by an intermediate zero. A zero partial numerator at a positive
index terminates the fraction (the flag becomes `true`) and freezes the later convergents. -/
@[expose]
def continuedFractionContinuants (a b : ℕ → ℂ) (k : ℕ) : ℕ → ℂ × ℂ × Bool
  | 0 => (0, 1, false)
  | 1 => (a k, b k, false)
  | n + 2 =>
    let u := continuedFractionContinuants a b k (n + 1)
    let v := continuedFractionContinuants a b k n
    if u.2.2 = true ∨ a (k + n + 1) = 0 then (u.1, u.2.1, true)
    else
      let p := GenContFract.nextConts (a (k + n + 1)) (b (k + n + 1))
        ⟨v.1, v.2.1⟩ ⟨u.1, u.2.1⟩
      (p.a, p.b, false)

/-- The zeroth continuants are `A₀ = 0`, `B₀ = 1`. -/
theorem continuedFractionContinuants_zero (a b : ℕ → ℂ) (k : ℕ) :
    continuedFractionContinuants a b k 0 = (0, 1, false) := by
  rw [continuedFractionContinuants]

/-- The first continuants are `A₁ = a_k`, `B₁ = b_k`. -/
theorem continuedFractionContinuants_one (a b : ℕ → ℂ) (k : ℕ) :
    continuedFractionContinuants a b k 1 = (a k, b k, false) := by
  rw [continuedFractionContinuants]

/-- The continuant recurrence with termination at a zero partial numerator. -/
theorem continuedFractionContinuants_add_two (a b : ℕ → ℂ) (k n : ℕ) :
    continuedFractionContinuants a b k (n + 2) =
      let u := continuedFractionContinuants a b k (n + 1)
      let v := continuedFractionContinuants a b k n
      if u.2.2 = true ∨ a (k + n + 1) = 0 then (u.1, u.2.1, true)
      else
        let p := GenContFract.nextConts (a (k + n + 1)) (b (k + n + 1))
          ⟨v.1, v.2.1⟩ ⟨u.1, u.2.1⟩
        (p.a, p.b, false) := by
  rw [continuedFractionContinuants]

/-- The `N`-th convergent `A_N/B_N` of the continued fraction started at index `k`, as a ratio
of continuants (`0` when `B_N = 0`). -/
@[expose]
def continuedFractionTail (a b : ℕ → ℂ) (k N : ℕ) : ℂ :=
  let p := continuedFractionContinuants a b k N
  p.1 / p.2.1

/-- The convergent is the ratio of the numerator and denominator continuants. -/
theorem continuedFractionTail_def (a b : ℕ → ℂ) (k N : ℕ) :
    continuedFractionTail a b k N =
      (continuedFractionContinuants a b k N).1 / (continuedFractionContinuants a b k N).2.1 :=
  rfl

/-- `HasContinuedFraction a b v`: the convergents of `a₀/(b₀ + a₁/(b₁ + ⋯))` tend to `v`. -/
@[expose]
def HasContinuedFraction (a b : ℕ → ℂ) (v : ℂ) : Prop :=
  Tendsto (continuedFractionTail a b 0) atTop (𝓝 v)

/-- A continued fraction has value `v` exactly when its convergents tend to `v`. -/
theorem hasContinuedFraction_iff {a b : ℕ → ℂ} {v : ℂ} :
    HasContinuedFraction a b v ↔ Tendsto (continuedFractionTail a b 0) atTop (𝓝 v) := Iff.rfl

/-- The odd product `1 · 3 ⋯ (2n + 1) = ∏_{j=0}^{n} (2j + 1)`. -/
@[expose]
def oddProduct (n : ℕ) : ℂ := ∏ j ∈ Finset.range (n + 1), (2 * j + 1 : ℂ)

/-- The odd product as a finite product. -/
theorem oddProduct_def (n : ℕ) : oddProduct n = ∏ j ∈ Finset.range (n + 1), (2 * j + 1 : ℂ) :=
  rfl

/-- The odd product is the double factorial `(2n + 1)!!` (Mathlib's `Nat.doubleFactorial`). -/
theorem oddProduct_eq_doubleFactorial (n : ℕ) :
    oddProduct n = (Nat.doubleFactorial (2 * n + 1) : ℂ) := by
  induction n with
  | zero => simp [oddProduct]
  | succ n ih =>
    rw [oddProduct, Finset.prod_range_succ, ← oddProduct, ih,
      show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring, Nat.doubleFactorial_add_two]
    push_cast
    ring

/-- `orderedZero f S k`: a zero `z ∈ S` of `f` with exactly `k - 1` zeros of `f` in `S` of
strictly smaller modulus, chosen by `Classical.epsilon` (so `k = 0` and `k = 1` both ask for no
closer zero, `ncard` counts an infinite set as `0`, and the value is junk when no such zero exists;
existence is proved separately, see `orderedZero_spec_iff`). -/
@[expose]
def orderedZero (f : ℂ → ℂ) (S : Set ℂ) (k : ℕ) : ℂ :=
  Classical.epsilon (fun z => z ∈ S ∧ f z = 0 ∧
    ({w : ℂ | w ∈ S ∧ f w = 0 ∧ ‖w‖ < ‖z‖} : Set ℂ).ncard = k - 1)

/-- The defining choice of an ordered zero. -/
theorem orderedZero_def (f : ℂ → ℂ) (S : Set ℂ) (k : ℕ) :
    orderedZero f S k = Classical.epsilon (fun z => z ∈ S ∧ f z = 0 ∧
      ({w : ℂ | w ∈ S ∧ f w = 0 ∧ ‖w‖ < ‖z‖} : Set ℂ).ncard = k - 1) := rfl

/-- The coefficients `c₀ = lim f(t)`, `c_{n+1} = lim t^{n+1} (f(t) - Σ_{j ≤ n} c_j t^{-j})` as
`t → +∞`, extracted successively by `limUnder`. Each is a junk value unless the limits exist,
which theorems asserting an expansion must establish separately. -/
@[expose]
def asymptoticCoeff (f : ℝ → ℂ) : ℕ → ℂ
  | 0 => limUnder atTop f
  | n + 1 => limUnder atTop (fun t : ℝ => (t : ℂ) ^ (n + 1) *
      (f t - ∑ j ∈ Finset.range (n + 1),
        asymptoticCoeff f (n - j) * (t : ℂ) ^ (-((n - j : ℕ) : ℤ))))
termination_by n => n

/-- The leading coefficient is the limit of `f` at `+∞`. -/
theorem asymptoticCoeff_zero (f : ℝ → ℂ) : asymptoticCoeff f 0 = limUnder atTop f := by
  rw [asymptoticCoeff]

/-- The successive extraction of the coefficient of `t^{-(n+1)}`. -/
theorem asymptoticCoeff_succ (f : ℝ → ℂ) (n : ℕ) :
    asymptoticCoeff f (n + 1) = limUnder atTop (fun t : ℝ => (t : ℂ) ^ (n + 1) *
      (f t - ∑ j ∈ Finset.range (n + 1),
        asymptoticCoeff f (n - j) * (t : ℂ) ^ (-((n - j : ℕ) : ℤ)))) := by
  rw [asymptoticCoeff]

end DLMF.Core
