/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Core.Basic
import DLMF.Elliptic.Basic.Amplitude
public import DLMF.JacobiElliptic.Basic.Definitions
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import DLMF.Elliptic.Basic.Integrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy

/-!
# Legendre's elliptic integrals: definitions (DLMF §§19.1–19.2)

DLMF 19.2 defines Legendre's integrals for complex amplitude `φ`, modulus `k` and
characteristic `α²` as integrals along the **line segment** from `0` to `φ`, with **principal**
square roots (DLMF §19.1). This file defines them, together with the complementary complete
integrals and Bulirsch's integrals, and bridges them to the real integrals.

## Main definitions

* `Core.primitive`, `principalValueSegmentIntegral`: the integral along the segment
  `[0, w]` and its Cauchy principal value.
* `incompleteEllipticF`, `incompleteEllipticE`, `incompleteEllipticD`, `incompleteEllipticPi`:
  `F(φ, k)`, `E(φ, k)`, `D(φ, k)` and `Π(φ, α², k)` (DLMF 19.2.4–19.2.7), with the Cauchy principal
  value in `Π` when `1 - α² sin²θ` vanishes at an interior point of the path.
* `completeEllipticE`, `completeEllipticD`, `completeEllipticPi`: the complete integrals `E(k)`,
  `D(k)`, `Π(α², k)` (DLMF 19.2.8); `K(k) = F(π/2, k)` is
  `DLMF.EllipticIntegrals.completeEllipticK`.
* `complementaryEllipticK`, `complementaryEllipticE`: Legendre's complementary integrals `K'`, `E'`
  (DLMF 19.2.8_1, 19.2.8_2, 19.2.9), with branch point at `k = 0` and principal branch
  `|ph k| ≤ π`.
* `bulirschCel`, `bulirschEl1`, `bulirschEl2`, `bulirschEl3`: Bulirsch's integrals
  (DLMF 19.2.11, 19.2.11_5, 19.2.12, 19.2.16).

## Main results

* `completeEllipticD_zero`: `D(0) = π/4`.
* `completeEllipticK_neg`, `completeEllipticE_neg`: `K` and `E` are even (DLMF §19.2(ii)).
* `differentiableOn_completeEllipticK`, `differentiableOn_completeEllipticE`: holomorphy of the
  principal `K`, `E` off the cuts (DLMF §19.2(ii)).
* `completeEllipticK_eq_incompleteEllipticF`: `K(k) = F(π/2, k)` for all complex `k` (DLMF 19.2.8).
* `complementaryEllipticK_of_re_pos`, `complementaryEllipticK_of_re_neg_of_im_pos`,
  `complementaryEllipticK_of_re_neg_of_im_neg`: the three cases of DLMF 19.2.9.
* `incompleteEllipticF_eq_ofReal`, `incompleteEllipticE_eq_ofReal`,
  `incompleteEllipticPi_eq_ofReal`, `completeEllipticK_eq_ofReal`, `completeEllipticE_eq_ofReal`:
  bridges to the real integrals of `DLMF.Elliptic.Real`.

## Implementation notes

* **Path integrals.** `Core.primitive f w = ∫₀¹ w f(t w) dt` is the integral of `f` along
  the segment `[0, w]`; for real `w` it is the interval integral `∫₀^w f`
  (`primitive_ofReal`).
* **Principal values.** `principalValueSegmentIntegral g f w` is the limit, as `ε → 0+`, of the
  segment integral of `f` over the part of the path where `‖g‖ ≥ ε`. For a simple zero of `g` this
  excises an asymptotically symmetric neighbourhood, so the limit is the Cauchy principal value
  (DLMF §1.4(v)); when `g` is bounded away from `0` on the path it is the ordinary integral
  (`principalValueSegmentIntegral_eq_primitive`). `Π` and Bulirsch's `cel`, `el3` use
  it with `g = 1 - α² sin²θ`, resp. `g = cos²θ + p sin²θ`.
* **Branches.** Powers are Mathlib's principal `cpow` (argument in `(-π, π]`), which is DLMF's
  principal square root off the cut. Outside DLMF's domains (19.2(ii): `1 - sin²φ` and
  `1 - k² sin²φ` in `ℂ \ (-∞, 0]`, except that one of them may be `0`, and
  `1 - α² sin²φ ≠ 0`) the definitions are totalized: a non-integrable integrand gives `0`, a
  non-existent principal value gives `limUnder`'s junk value.
* **K and K'.** `K(k)` and the literal `K(k') = completeEllipticKPrime k` are the definitions of
  `DLMF.JacobiElliptic` (Chapter 22). The literal integral (19.2.8_1) is a function of `k²` and
  is discontinuous across the imaginary axis; DLMF's `K'` is its continuation from `k > 0` to
  `ℂ \ (-∞, 0]`, given explicitly by (19.2.9). `complementaryEllipticK`, `complementaryEllipticE`
  are defined by (19.2.9); on the imaginary axis they take the limit from `Re k > 0`, and on the cut
  `(-∞, 0)` (where 19.2.9 is silent) the limit from `Im k > 0`. Numerically (mpmath) the
  definition is continuous across the imaginary axis and satisfies Legendre's relation
  (19.7.1) at complex `k` with `Re k < 0`.
* **Bridges.** For real `φ` and real `k` with `k² ≤ 1` the complex integrals are the real
  `DLMF.Elliptic.Real.incompleteEllipticFOfParameter/Em/Pim` (parameter `m = k²`); the complete
  integrals are `Real.completeEllipticKOfParameter/Em`. The bridges to the real integrals of
  `lean-codes` (Carlson) are in `DLMF.EllipticIntegrals.Legendre`.

The zero-modulus evaluation of `D` uses Mathlib's `integral_sin_sq`. The real bridges use
`Complex.ofReal_cpow` on nonnegative bases.

## References

* NIST DLMF §§19.1, 19.2.
-/

public noncomputable section

open Complex Set Filter MeasureTheory intervalIntegral
open scoped Real Topology

namespace DLMF.EllipticIntegrals

open DLMF.JacobiElliptic

/-! ### Path integrals along a segment and principal values -/

/-- The integral of `f` along the line segment from `0` to `w` is `∫₀¹ w f(t w) dt`. -/
theorem primitive_eq_integral (f : ℂ → ℂ) (w : ℂ) :
    Core.primitive f w = ∫ t in (0 : ℝ)..1, w * f (t * w) := by
  simp only [Core.primitive, Core.segmentIntegral, sub_zero, zero_add,
    intervalIntegral.integral_const_mul]

/-- The Cauchy principal value of the integral of `f` along the segment `[0, w]`, with the
singularities located at the zeros of `g`: the limit as `ε → 0+` of the integral over the part
of the path where `‖g‖ ≥ ε`. -/
@[expose]
def principalValueSegmentIntegral (g f : ℂ → ℂ) (w : ℂ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε : ℝ =>
    ∫ t in (0 : ℝ)..1, if ε ≤ ‖g (t * w)‖ then w * f (t * w) else 0

/-- The defining equation of `principalValueSegmentIntegral`. -/
theorem principalValueSegmentIntegral_def (g f : ℂ → ℂ) (w : ℂ) :
    principalValueSegmentIntegral g f w =
      limUnder (𝓝[>] (0 : ℝ)) fun ε : ℝ => ∫ t in (0 : ℝ)..1, if ε ≤ ‖g (t * w)‖ then w * f (t * w)
        else 0 := rfl

/-- For real `φ` the segment integral is the interval integral `∫₀^φ f`. -/
theorem primitive_ofReal (f : ℂ → ℂ) (φ : ℝ) :
    Core.primitive f φ = ∫ θ in (0 : ℝ)..φ, f θ := by
  rw [primitive_eq_integral, intervalIntegral.integral_const_mul]
  have h := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1)
    (fun θ : ℝ => f θ) φ
  simp only [zero_mul, one_mul, Complex.real_smul] at h
  rw [← h]
  congr 2
  funext t
  push_cast
  ring_nf

/-- The principal value is the ordinary segment integral when `g` is bounded away from `0` on the
path. -/
theorem principalValueSegmentIntegral_eq_primitive {g f : ℂ → ℂ} {w : ℂ}
    {δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, δ ≤ ‖g (t * w)‖) :
    principalValueSegmentIntegral g f w = Core.primitive f w := by
  rw [principalValueSegmentIntegral, primitive_eq_integral]
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp [hε.2.le.trans (hg t ht)]

/-- The principal value over the degenerate segment `[0, 0]` is `0`. -/
theorem principalValueSegmentIntegral_zero (g f : ℂ → ℂ) : principalValueSegmentIntegral
    g f 0 = 0 := by
  rw [principalValueSegmentIntegral]
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' (Eventually.of_forall fun ε => ?_))
  simp

/-- If `1 - z` lies in the slit plane, so does `1 - s z` for `0 ≤ s ≤ 1`. -/
theorem one_sub_mul_ofReal_mem_slitPlane {z : ℂ} (hz : 1 - z ∈ slitPlane) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) : 1 - z * s ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hz ⊢
  simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, sub_im, one_im,
    mul_im, zero_sub, neg_eq_zero, ne_eq] at hz ⊢
  rcases hs0.lt_or_eq with hs | hs
  · by_cases him : z.im = 0
    · simp only [him, not_true_eq_false, or_false] at hz
      left
      rcases le_or_gt z.re 0 with h | h
      · nlinarith
      · nlinarith
    · right; rw [zero_add]; exact mul_ne_zero him hs.ne'
  · subst hs; left; simp

/-- For real `θ`, `1 - k² sin²θ` lies in the slit plane when `1 - k²` does
(`k² ∉ [1, ∞)`, the principal domain of `K` and `E`). -/
theorem one_sub_sq_mul_sin_sq_mem_slitPlane {k : ℂ} (hk : 1 - k ^ 2 ∈ slitPlane) (θ : ℝ) :
    1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2 ∈ slitPlane := by
  have := one_sub_mul_ofReal_mem_slitPlane hk (sq_nonneg (Real.sin θ)) (Real.sin_sq_le_one θ)
  simpa using this

/-! ### Legendre's incomplete integrals (DLMF 19.2.4–19.2.7) -/

/-- Legendre's incomplete elliptic integral of the first kind (DLMF 19.2.4),
`F(φ, k) = ∫₀^φ (1 - k² sin²θ)^{-1/2} dθ` along the segment `[0, φ]`, principal square root.
DLMF's domain: `1 - sin²φ, 1 - k² sin²φ ∈ ℂ \ (-∞, 0]`, one of them possibly `0`. -/
@[expose,
  dlmf 19.2.E4, dlmf 19.1.E2]
def incompleteEllipticF (φ k : ℂ) : ℂ :=
  Core.primitive (fun θ => (1 - k ^ 2 * Complex.sin θ ^ 2) ^ (-(1 / 2 : ℂ))) φ

/-- The defining equation of `incompleteEllipticF`. -/
theorem incompleteEllipticF_def (φ k : ℂ) :
    incompleteEllipticF φ k =
      Core.primitive (fun θ => (1 - k ^ 2 * Complex.sin θ ^ 2) ^ (-(1 / 2 : ℂ))) φ := rfl

/-- Legendre's incomplete elliptic integral of the second kind (DLMF 19.2.5),
`E(φ, k) = ∫₀^φ (1 - k² sin²θ)^{1/2} dθ` along the segment `[0, φ]`, principal square root.
It is well defined at `k² = sin²φ = 1`. -/
@[expose,
  dlmf 19.2.E5, dlmf 19.1.E2]
def incompleteEllipticE (φ k : ℂ) : ℂ :=
  Core.primitive (fun θ => (1 - k ^ 2 * Complex.sin θ ^ 2) ^ (1 / 2 : ℂ)) φ

/-- The defining equation of `incompleteEllipticE`. -/
theorem incompleteEllipticE_def (φ k : ℂ) :
    incompleteEllipticE φ k =
      Core.primitive (fun θ => (1 - k ^ 2 * Complex.sin θ ^ 2) ^ (1 / 2 : ℂ)) φ := rfl

/-- Jahnke's integral (DLMF 19.2.6), `D(φ, k) = ∫₀^φ sin²θ (1 - k² sin²θ)^{-1/2} dθ` along the
segment `[0, φ]`; `D = (F - E)/k²` is `incompleteEllipticD_eq`. -/
@[expose,
  dlmf 19.2.E6]
def incompleteEllipticD (φ k : ℂ) : ℂ :=
  Core.primitive
    (fun θ => Complex.sin θ ^ 2 * (1 - k ^ 2 * Complex.sin θ ^ 2) ^ (-(1 / 2 : ℂ))) φ

/-- Legendre's incomplete elliptic integral of the third kind (DLMF 19.2.7),
`Π(φ, α², k) = ∫₀^φ (1 - α² sin²θ)⁻¹ (1 - k² sin²θ)^{-1/2} dθ` along the segment `[0, φ]`; the
**Cauchy principal value** is taken when `1 - α² sin²θ` vanishes at an interior point of the
path (DLMF §19.2(ii)). DLMF requires `1 - α² sin²φ ≠ 0`. The second argument is the
characteristic `α²` itself (DLMF's argument order). -/
@[expose,
  dlmf 19.2.E7, dlmf 19.1.E2]
def incompleteEllipticPi (φ α2 k : ℂ) : ℂ :=
  principalValueSegmentIntegral (fun θ => 1 - α2 * Complex.sin θ ^ 2)
    (fun θ => (1 - α2 * Complex.sin θ ^ 2)⁻¹ * (1 - k ^ 2 * Complex.sin θ ^ 2) ^ (-(1 / 2 : ℂ))) φ

/-- The defining equation of `incompleteEllipticPi`. -/
theorem incompleteEllipticPi_def (φ α2 k : ℂ) :
    incompleteEllipticPi φ α2 k =
      principalValueSegmentIntegral (fun θ => 1 - α2 * Complex.sin θ ^ 2) (fun θ => (1 - α2 *
        Complex.sin θ ^ 2)⁻¹ * (1 - k ^ 2 * Complex.sin θ ^ 2) ^ (-(1 / 2 : ℂ))) φ := rfl

/-! ### Complete integrals (DLMF 19.2.8) -/

/-- Legendre's complete integral of the second kind (DLMF 19.2.8), `E(k) = E(π/2, k)`, principal
branch `|ph(1 - k²)| ≤ π` (cuts `(-∞, -1] ∪ [1, ∞)` in `k`). The first kind is the existing
`DLMF.EllipticIntegrals.completeEllipticK`. -/
@[expose,
  dlmf 19.2.E8, dlmf 19.1.E1]
def completeEllipticE (k : ℂ) : ℂ := incompleteEllipticE (π / 2) k

/-- The defining equation of `completeEllipticE`. -/
theorem completeEllipticE_def (k : ℂ) :
    completeEllipticE k = incompleteEllipticE (π / 2) k := rfl

/-- The complete integral `D(k) = D(π/2, k)` on the principal branch (DLMF 19.2.8).
For `k ≠ 0` and `1 - k² ∈ slitPlane` it equals `(K(k) - E(k))/k²`. At zero it equals `π/4`. -/
@[expose,
  dlmf 19.2.E8]
def completeEllipticD (k : ℂ) : ℂ := incompleteEllipticD (π / 2) k

/-- Legendre's complete integral of the third kind (DLMF 19.2.8), `Π(α², k) = Π(π/2, α², k)`
(a Cauchy principal value for real `α² > 1`). -/
@[expose,
  dlmf 19.2.E8, dlmf 19.1.E1]
def completeEllipticPi (α2 k : ℂ) : ℂ := incompleteEllipticPi (π / 2) α2 k

/-- The defining equation of `completeEllipticPi`. -/
theorem completeEllipticPi_def (α2 k : ℂ) :
    completeEllipticPi α2 k = incompleteEllipticPi (π / 2) α2 k := rfl

/-! ### Complementary complete integrals (DLMF 19.2.8_1, 19.2.8_2, 19.2.9) -/

/-- Legendre's complementary complete integral of the first kind `K'(k)` (DLMF 19.2.8_1, 19.2.9):
the continuation of `∫₀¹ dt/(√(1-t²) √(1-(1-k²)t²)) = K(k')` from `k > 0` to `ℂ \ (-∞, 0]`
(branch point at `k = 0`, principal branch `|ph k| ≤ π`), given by (19.2.9):
`K'(k) = K(k')` for `|ph k| ≤ π/2` and `K'(k) = K(k') ∓ 2i K(-k)` for `π/2 < ±ph k < π`, where
`K(k') = completeEllipticKPrime k` is the literal integral. On the imaginary axis the value is the
limit from `Re k > 0`; on the cut `(-∞, 0)`, the limit from `Im k > 0`. -/
@[expose,
  dlmf 19.2.E8_1]
def complementaryEllipticK (k : ℂ) : ℂ :=
  if 0 < k.re ∨ (k.re = 0 ∧ 0 ≤ k.im) then completeEllipticKPrime k
  else if 0 ≤ k.im then completeEllipticKPrime k - 2 * I * completeEllipticK (-k)
  else completeEllipticKPrime k + 2 * I * completeEllipticK (-k)

/-- The defining equation of `complementaryEllipticK`. -/
theorem complementaryEllipticK_def (k : ℂ) :
    complementaryEllipticK k =
      if 0 < k.re ∨ (k.re = 0 ∧ 0 ≤ k.im) then completeEllipticKPrime k else if 0 ≤ k.im then
        completeEllipticKPrime k - 2 * I * completeEllipticK (-k) else completeEllipticKPrime k + 2
        * I * completeEllipticK (-k) := rfl

/-- Legendre's complementary complete integral of the second kind `E'(k)` (DLMF 19.2.8_2, 19.2.9):
the continuation of `∫₀¹ √(1-(1-k²)t²)/√(1-t²) dt = E(k')` from `k > 0` to `ℂ \ (-∞, 0]`, given by
`E'(k) = E(k')` for `|ph k| ≤ π/2` and `E'(k) = E(k') ∓ 2i (K(-k) - E(-k))` for
`π/2 < ±ph k < π`, with `k' = √(1-k²)` principal; boundary conventions as for
`complementaryEllipticK`. -/
@[expose,
  dlmf 19.2.E8_2]
def complementaryEllipticE (k : ℂ) : ℂ :=
  if 0 < k.re ∨ (k.re = 0 ∧ 0 ≤ k.im) then completeEllipticE (jacobiComodulus k)
  else if 0 ≤ k.im then
    completeEllipticE (jacobiComodulus k) - 2 * I *
        (completeEllipticK (-k) - completeEllipticE (-k))
  else completeEllipticE (jacobiComodulus k) + 2 * I *
      (completeEllipticK (-k) - completeEllipticE (-k))

/-- The defining equation of `complementaryEllipticE`. -/
theorem complementaryEllipticE_def (k : ℂ) :
    complementaryEllipticE k =
      if 0 < k.re ∨ (k.re = 0 ∧ 0 ≤ k.im) then completeEllipticE (jacobiComodulus k) else if 0 ≤
        k.im then completeEllipticE (jacobiComodulus k) - 2 * I * (completeEllipticK (-k) -
        completeEllipticE (-k)) else completeEllipticE (jacobiComodulus k) + 2 * I *
        (completeEllipticK (-k) - completeEllipticE (-k)) := rfl

/-! ### Bulirsch's integrals (DLMF 19.2.11–19.2.16) -/

/-- Bulirsch's complete integral (DLMF 19.2.11),
`cel(k_c, p, a, b) =
∫₀^{π/2} (a cos²θ + b sin²θ)/(cos²θ + p sin²θ) · (cos²θ + k_c² sin²θ)^{-1/2} dθ`
for real `a, b, p` (`p ≠ 0`) and complex `k_c ≠ 0`; a Cauchy principal value when `p < 0`. -/
@[expose,
  dlmf 19.2.E11]
def bulirschCel (kc : ℂ) (p a b : ℝ) : ℂ :=
  principalValueSegmentIntegral (fun θ => Complex.cos θ ^ 2 + p * Complex.sin θ ^ 2)
    (fun θ => (a * Complex.cos θ ^ 2 + b * Complex.sin θ ^ 2) /
      (Complex.cos θ ^ 2 + p * Complex.sin θ ^ 2) *
        (Complex.cos θ ^ 2 + kc ^ 2 * Complex.sin θ ^ 2) ^ (-(1 / 2 : ℂ))) (π / 2)

/-- The defining equation of `bulirschCel`. -/
theorem bulirschCel_def (kc : ℂ) (p a b : ℝ) :
    bulirschCel kc p a b =
      principalValueSegmentIntegral (fun θ => Complex.cos θ ^ 2 + p * Complex.sin θ ^ 2) (fun θ =>
        (a * Complex.cos θ ^ 2 + b * Complex.sin θ ^ 2) / (Complex.cos θ ^ 2 + p * Complex.sin θ ^
        2) * (Complex.cos θ ^ 2 + kc ^ 2 * Complex.sin θ ^ 2) ^ (-(1 / 2 : ℂ))) (π / 2) := rfl

/-- Bulirsch's incomplete integral of the first kind (DLMF 19.2.11_5),
`el1(x, k_c) = ∫₀^{arctan x} (cos²θ + k_c² sin²θ)^{-1/2} dθ` along the segment, principal
`arctan` and square root. -/
@[expose,
  dlmf 19.2.E11_5]
def bulirschEl1 (x kc : ℂ) : ℂ :=
  Core.primitive
      (fun θ => (Complex.cos θ ^ 2 + kc ^ 2 * Complex.sin θ ^ 2) ^ (-(1 / 2 : ℂ)))
    (Complex.arctan x)

/-- The defining equation of `bulirschEl1`. -/
theorem bulirschEl1_def (x kc : ℂ) :
    bulirschEl1 x kc =
      Core.primitive (fun θ => (Complex.cos θ ^ 2 + kc ^ 2 * Complex.sin θ ^ 2) ^ (-(1 / 2 : ℂ)))
        (Complex.arctan x) := rfl

/-- Bulirsch's incomplete integral of the second kind (DLMF 19.2.12),
`el2(x, k_c, a, b) = ∫₀^{arctan x} (a + b tan²θ) ((1 + tan²θ)(1 + k_c² tan²θ))^{-1/2} dθ`, real
`a, b`. -/
@[expose,
  dlmf 19.2.E12]
def bulirschEl2 (x kc : ℂ) (a b : ℝ) : ℂ :=
  Core.primitive (fun θ => (a + b * Complex.tan θ ^ 2) *
    ((1 + Complex.tan θ ^ 2) * (1 + kc ^ 2 * Complex.tan θ ^ 2)) ^ (-(1 / 2 : ℂ)))
    (Complex.arctan x)

/-- The defining equation of `bulirschEl2`. -/
theorem bulirschEl2_def (x kc : ℂ) (a b : ℝ) :
    bulirschEl2 x kc a b =
      Core.primitive (fun θ => (a + b * Complex.tan θ ^ 2) * ((1 + Complex.tan θ ^ 2) * (1 + kc ^ 2
        * Complex.tan θ ^ 2)) ^ (-(1 / 2 : ℂ))) (Complex.arctan x) := rfl

/-- Bulirsch's incomplete integral of the third kind (DLMF 19.2.16),
`el3(x, k_c, p) = ∫₀^{arctan x} dθ / ((cos²θ + p sin²θ) √(cos²θ + k_c² sin²θ))`, real `p`,
`x² ≠ -1/p`; a principal value at an interior zero of `cos²θ + p sin²θ` (as for `Π`). -/
@[expose,
  dlmf 19.2.E16]
def bulirschEl3 (x kc : ℂ) (p : ℝ) : ℂ :=
  principalValueSegmentIntegral (fun θ => Complex.cos θ ^ 2 + p * Complex.sin θ ^ 2)
    (fun θ => (Complex.cos θ ^ 2 + p * Complex.sin θ ^ 2)⁻¹ *
      (Complex.cos θ ^ 2 + kc ^ 2 * Complex.sin θ ^ 2) ^ (-(1 / 2 : ℂ))) (Complex.arctan x)

/-- The defining equation of `bulirschEl3`. -/
theorem bulirschEl3_def (x kc : ℂ) (p : ℝ) :
    bulirschEl3 x kc p =
      principalValueSegmentIntegral (fun θ => Complex.cos θ ^ 2 + p * Complex.sin θ ^ 2) (fun θ =>
        (Complex.cos θ ^ 2 + p * Complex.sin θ ^ 2)⁻¹ * (Complex.cos θ ^ 2 + kc ^ 2 * Complex.sin θ
        ^ 2) ^ (-(1 / 2 : ℂ))) (Complex.arctan x) := rfl

/-! ### Real-amplitude forms and bridges -/

/-- `F(φ, k)` for real `φ` is the interval integral `∫₀^φ (1 - k² sin²θ)^{-1/2} dθ`. -/
theorem incompleteEllipticF_ofReal_eq_integral (φ : ℝ) (k : ℂ) :
    incompleteEllipticF φ k = ∫ θ in (0 : ℝ)..φ,
        (1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) := by
  rw [incompleteEllipticF, primitive_ofReal]
  simp only [← Complex.ofReal_sin]

/-- `E(φ, k)` for real `φ` is the interval integral `∫₀^φ (1 - k² sin²θ)^{1/2} dθ`. -/
theorem incompleteEllipticE_ofReal_eq_integral (φ : ℝ) (k : ℂ) :
    incompleteEllipticE φ k = ∫ θ in (0 : ℝ)..φ,
        (1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ (1 / 2 : ℂ) := by
  rw [incompleteEllipticE, primitive_ofReal]
  simp only [← Complex.ofReal_sin]

/-- `D(φ, k)` for real `φ` is the interval integral `∫₀^φ sin²θ (1 - k² sin²θ)^{-1/2} dθ`. -/
theorem incompleteEllipticD_ofReal_eq_integral (φ : ℝ) (k : ℂ) :
    incompleteEllipticD φ k = ∫ θ in (0 : ℝ)..φ,
      (Real.sin θ : ℂ) ^ 2 * (1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) := by
  rw [incompleteEllipticD, primitive_ofReal]
  simp only [← Complex.ofReal_sin]

/-- DLMF 19.2.8: `K(k) = F(π/2, k)`, bridging the Chapter 22 definition
`DLMF.EllipticIntegrals.completeEllipticK` (all complex `k`). -/
@[dlmf 19.2.E8]
theorem completeEllipticK_eq_incompleteEllipticF (k : ℂ) : completeEllipticK k =
    incompleteEllipticF (π / 2) k := by
  rw [show ((π : ℂ) / 2) = ((π / 2 : ℝ) : ℂ) by push_cast; ring,
                                                  incompleteEllipticF_ofReal_eq_integral,
    completeEllipticK]

/-- `E(k)` is the integral `∫₀^{π/2} (1 - k² sin²θ)^{1/2} dθ`. -/
theorem completeEllipticE_eq_integral (k : ℂ) :
    completeEllipticE k = ∫ θ in (0 : ℝ)..(π / 2),
        (1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ (1 / 2 : ℂ) := by
  rw [completeEllipticE, show ((π : ℂ) / 2) = ((π / 2 : ℝ) : ℂ) by push_cast; ring,
    incompleteEllipticE_ofReal_eq_integral]

/-- `D(k)` is the integral `∫₀^{π/2} sin²θ (1 - k² sin²θ)^{-1/2} dθ`. -/
theorem completeEllipticD_eq_integral (k : ℂ) :
    completeEllipticD k = ∫ θ in (0 : ℝ)..(π / 2),
      (Real.sin θ : ℂ) ^ 2 * (1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) := by
  rw [completeEllipticD, show ((π : ℂ) / 2) = ((π / 2 : ℝ) : ℂ) by push_cast; ring,
    incompleteEllipticD_ofReal_eq_integral]

/-- At zero modulus the defining integral of `D` reduces to the integral of `sin²`. -/
@[simp]
theorem completeEllipticD_zero : completeEllipticD 0 = (π : ℂ) / 4 := by
  rw [completeEllipticD_eq_integral]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    sub_zero, Complex.one_cpow, mul_one, ← ofReal_pow]
  rw [intervalIntegral.integral_ofReal, integral_sin_sq]
  simp only [Real.sin_zero, zero_mul, Real.cos_pi_div_two, mul_zero, sub_zero, zero_add]
  push_cast
  ring

/-- If `k² = m` with `m` real, the complex base is the cast of the corresponding real base. -/
private lemma one_sub_sq_mul_sin_sq_eq_ofReal {k : ℂ} {m : ℝ} (hk : k ^ 2 = m) (θ : ℝ) :
    1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2 = ((1 - m * Real.sin θ ^ 2 : ℝ) : ℂ) := by
  rw [hk]; push_cast; ring

/-- Bridge to the real integral of the first kind: if `k² = m` is real with `m ≤ 1` and `φ` is
real, `F(φ, k) = Real.incompleteEllipticFOfParameter φ m`. -/
theorem incompleteEllipticF_eq_ofReal {k : ℂ} {m : ℝ} (hk : k ^ 2 = m) (hm : m ≤ 1) (φ : ℝ) :
    incompleteEllipticF φ k = (DLMF.Elliptic.Real.incompleteEllipticFOfParameter φ m : ℂ) := by
  rw [incompleteEllipticF_ofReal_eq_integral, DLMF.Elliptic.Real.incompleteEllipticFOfParameter,
    ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hpos : 0 ≤ 1 - m * Real.sin θ ^ 2 := by
    nlinarith [Real.sin_sq_le_one θ, sq_nonneg (Real.sin θ)]
  rw [one_sub_sq_mul_sin_sq_eq_ofReal hk,
    show (-(1 / 2 : ℂ)) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow hpos]

/-- Bridge to the real integral of the second kind: if `k² = m` is real with `m ≤ 1` and `φ` is
real, `E(φ, k) = Real.incompleteEllipticEOfParameter φ m`. -/
theorem incompleteEllipticE_eq_ofReal {k : ℂ} {m : ℝ} (hk : k ^ 2 = m) (hm : m ≤ 1) (φ : ℝ) :
    incompleteEllipticE φ k = (DLMF.Elliptic.Real.incompleteEllipticEOfParameter φ m : ℂ) := by
  rw [incompleteEllipticE_ofReal_eq_integral, DLMF.Elliptic.Real.incompleteEllipticEOfParameter,
    ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hpos : 0 ≤ 1 - m * Real.sin θ ^ 2 := by
    nlinarith [Real.sin_sq_le_one θ, sq_nonneg (Real.sin θ)]
  rw [one_sub_sq_mul_sin_sq_eq_ofReal hk, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow hpos]

/-- Bridge for the complete integral of the first kind: if `k² = m` is real, `m ≤ 1`,
`K(k) = Real.completeEllipticKOfParameter m`. -/
theorem completeEllipticK_eq_ofReal {k : ℂ} {m : ℝ} (hk : k ^ 2 = m) (hm : m ≤ 1) :
    completeEllipticK k = (DLMF.Elliptic.Real.completeEllipticKOfParameter m : ℂ) := by
  rw [completeEllipticK_eq_incompleteEllipticF, show ((π : ℂ) / 2) = ((π / 2 : ℝ) : ℂ) by
      push_cast; ring,
    incompleteEllipticF_eq_ofReal hk hm,
        DLMF.Elliptic.Real.incompleteEllipticFOfParameter_pi_div_two]

/-- Bridge for the complete integral of the second kind: if `k² = m` is real, `m ≤ 1`,
`E(k) = Real.completeEllipticEOfParameter m`. -/
theorem completeEllipticE_eq_ofReal {k : ℂ} {m : ℝ} (hk : k ^ 2 = m) (hm : m ≤ 1) :
    completeEllipticE k = (DLMF.Elliptic.Real.completeEllipticEOfParameter m : ℂ) := by
  rw [completeEllipticE, show ((π : ℂ) / 2) = ((π / 2 : ℝ) : ℂ) by push_cast; ring,
    incompleteEllipticE_eq_ofReal hk hm,
        DLMF.Elliptic.Real.incompleteEllipticEOfParameter_pi_div_two]

/-- `Π(φ, α², k)` is the ordinary segment integral when `1 - α² sin²θ` is bounded away from `0`
on the path. -/
theorem incompleteEllipticPi_eq_primitive {φ α2 k : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, δ ≤ ‖1 - α2 * Complex.sin (t * φ) ^ 2‖) :
    incompleteEllipticPi φ α2 k = Core.primitive
      (fun θ => (1 - α2 * Complex.sin θ ^ 2)⁻¹ * (1 - k ^ 2 * Complex.sin θ ^ 2) ^ (-(1 / 2 : ℂ)))
        φ :=
  principalValueSegmentIntegral_eq_primitive hδ h

/-- For real `φ` and real `α² < 1` the principal value in `Π` is not needed:
`Π(φ, α², k) = ∫₀^φ (1 - α² sin²θ)⁻¹ (1 - k² sin²θ)^{-1/2} dθ`. -/
theorem incompleteEllipticPi_ofReal_eq_integral (φ : ℝ) {α2 : ℝ} (hα : α2 < 1) (k : ℂ) :
    incompleteEllipticPi φ α2 k = ∫ θ in (0 : ℝ)..φ, ((1 - α2 * (Real.sin θ : ℂ) ^ 2)⁻¹ *
      (1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ))) := by
  rw [incompleteEllipticPi_eq_primitive (δ := min 1 (1 - α2))
      (lt_min one_pos (by linarith)),
    primitive_ofReal]
  · simp only [← Complex.ofReal_sin]
  · intro t _
    have hs := Real.sin_sq_le_one (t * φ)
    have hs0 := sq_nonneg (Real.sin (t * φ))
    have hre : (1 - (α2 : ℂ) * Complex.sin (t * φ) ^ 2) =
        ((1 - α2 * Real.sin (t * φ) ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hre, Complex.norm_real, Real.norm_eq_abs]
    have hpos : min 1 (1 - α2) ≤ 1 - α2 * Real.sin (t * φ) ^ 2 := by
      rcases le_or_gt α2 0 with h | h
      · exact (min_le_left _ _).trans (by nlinarith)
      · exact (min_le_right _ _).trans (by nlinarith)
    exact hpos.trans (le_abs_self _)

/-- Bridge to the real integral of the third kind: for real `φ`, real `α² < 1` and `k² = m` real
with `m ≤ 1`, `Π(φ, α², k) = Real.incompleteEllipticPiOfParameter φ α² m`. -/
theorem incompleteEllipticPi_eq_ofReal {k : ℂ} {m α2 : ℝ} (hk : k ^ 2 = m)
    (hm : m ≤ 1) (hα : α2 < 1)
    (φ : ℝ) : incompleteEllipticPi φ α2 k =
        (DLMF.Elliptic.Real.incompleteEllipticPiOfParameter φ α2 m : ℂ) := by
  rw [incompleteEllipticPi_ofReal_eq_integral φ hα,
      DLMF.Elliptic.Real.incompleteEllipticPiOfParameter,
    ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hpos : 0 ≤ 1 - m * Real.sin θ ^ 2 := by
    nlinarith [Real.sin_sq_le_one θ, sq_nonneg (Real.sin θ)]
  simp only [DLMF.Elliptic.piIntegrand]
  rw [one_sub_sq_mul_sin_sq_eq_ofReal hk,
    show (-(1 / 2 : ℂ)) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow hpos]
  push_cast; ring

/-- `K(k') = K'` literal: `completeEllipticK (k') = completeEllipticKPrime k` for the principal
`k' = √(1-k²)`. -/
theorem completeEllipticK_jacobiComodulusk (k : ℂ) :
    completeEllipticK (jacobiComodulus k) = completeEllipticKPrime k := by
  have h : jacobiComodulus k ^ 2 = 1 - k ^ 2 := by
    rw [jacobiComodulus, one_div, Complex.cpow_ofNat_inv_pow]
  simp only [completeEllipticK, completeEllipticKPrime, h]

/-- DLMF 19.2.9, first case: `K'(k) = K(k')` and `E'(k) = E(k')` for `Re k > 0` (and on the upper
imaginary axis, the limit from `Re k > 0`). -/
@[dlmf 19.2.E9]
theorem complementaryEllipticK_of_re_pos {k : ℂ} (hk : 0 < k.re ∨ (k.re = 0 ∧ 0 ≤ k.im)) :
    complementaryEllipticK k = completeEllipticK (jacobiComodulus k) ∧
      complementaryEllipticE k = completeEllipticE (jacobiComodulus k) := by
  simp only [complementaryEllipticK, complementaryEllipticE, hk, ↓reduceIte,
      completeEllipticK_jacobiComodulusk, and_self]

/-- DLMF 19.2.9, second case: for `π/2 < ph k < π`, `K'(k) = K(k') - 2i K(-k)` and
`E'(k) = E(k') - 2i (K(-k) - E(-k))`. -/
@[dlmf 19.2.E9]
theorem complementaryEllipticK_of_re_neg_of_im_pos {k : ℂ} (hre : k.re < 0) (him : 0 < k.im) :
    complementaryEllipticK k = completeEllipticK (jacobiComodulus k) - 2 * I *
        completeEllipticK (-k) ∧
      complementaryEllipticE k = completeEllipticE (jacobiComodulus k) -
        2 * I * (completeEllipticK (-k) - completeEllipticE (-k)) := by
  simp only [complementaryEllipticK, complementaryEllipticE, not_lt.2 hre.le, hre.ne, him.le,
      false_or, false_and,
    ↓reduceIte, completeEllipticK_jacobiComodulusk, and_self]

/-- DLMF 19.2.9, third case: for `-π < ph k < -π/2`, `K'(k) = K(k') + 2i K(-k)` and
`E'(k) = E(k') + 2i (K(-k) - E(-k))`. -/
@[dlmf 19.2.E9]
theorem complementaryEllipticK_of_re_neg_of_im_neg {k : ℂ} (hre : k.re < 0) (him : k.im < 0) :
    complementaryEllipticK k = completeEllipticK (jacobiComodulus k) + 2 * I *
        completeEllipticK (-k) ∧
      complementaryEllipticE k = completeEllipticE (jacobiComodulus k) +
        2 * I * (completeEllipticK (-k) - completeEllipticE (-k)) := by
  simp only [complementaryEllipticK, complementaryEllipticE, not_lt.2 hre.le, hre.ne,
      not_le.2 him, false_or,
    ↓reduceIte, completeEllipticK_jacobiComodulusk, and_self]

/-! ### Parity and holomorphy of the complete integrals -/

/-- DLMF §19.2(ii): the principal values of `K(k)` and `E(k)` are even functions. -/
@[dlmf 19.2.ii]
theorem completeEllipticK_neg (k : ℂ) : completeEllipticK (-k) = completeEllipticK k := by
  simp [completeEllipticK]

/-- DLMF §19.2(ii): the principal value of `E(k)` is even. -/
@[dlmf 19.2.ii]
theorem completeEllipticE_neg (k : ℂ) : completeEllipticE (-k) = completeEllipticE k := by
  simp [completeEllipticE, incompleteEllipticE]

/-- `∫₀^b (1 - k² sin²θ)^s dθ` is holomorphic in `k` on the principal domain
`1 - k² ∈ ℂ \ (-∞, 0]`, for every exponent `s` and real `b`. -/
private lemma differentiableOn_integral_cpow (s : ℂ) (b : ℝ) :
    DifferentiableOn ℂ (fun k : ℂ => ∫ θ in (0 : ℝ)..b, (1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ s)
      {k | 1 - k ^ 2 ∈ slitPlane} := by
  have hU : IsOpen {k : ℂ | 1 - k ^ 2 ∈ slitPlane} :=
    isOpen_slitPlane.preimage (by fun_prop)
  refine Complex.differentiableOn_intervalIntegral_of_locally_dominated hU 0 b ?_ ?_ ?_
  · intro k hk
    refine (Continuous.cpow (by fun_prop) continuous_const fun θ =>
      one_sub_sq_mul_sin_sq_mem_slitPlane hk θ).aestronglyMeasurable
  · refine Eventually.of_forall fun θ k hk => ?_
    have hd : DifferentiableAt ℂ (fun x : ℂ => 1 - x ^ 2 * (Real.sin θ : ℂ) ^ 2) k := by fun_prop
    exact (hd.cpow (differentiableAt_const s)
      (one_sub_sq_mul_sin_sq_mem_slitPlane hk θ)).differentiableWithinAt
  · intro k0 hk0
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU k0 hk0
    have hball : Metric.closedBall k0 (ε / 2) ⊆ {k : ℂ | 1 - k ^ 2 ∈ slitPlane} :=
      (Metric.closedBall_subset_ball (by linarith)).trans hεU
    have hcomp : IsCompact (Metric.closedBall k0 (ε / 2) ×ˢ Icc (0 : ℝ) 1) :=
      (isCompact_closedBall _ _).prod isCompact_Icc
    have hcont : ContinuousOn (fun p : ℂ × ℝ => ‖(1 - p.1 ^ 2 * (p.2 : ℂ)) ^ s‖)
        (Metric.closedBall k0 (ε / 2) ×ˢ Icc (0 : ℝ) 1) := by
      refine ContinuousOn.norm (ContinuousOn.cpow (by fun_prop) continuousOn_const ?_)
      rintro ⟨k, u⟩ ⟨hk, hu⟩
      have := one_sub_mul_ofReal_mem_slitPlane (hball hk) hu.1 hu.2
      simpa using this
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont
    refine ⟨Metric.closedBall k0 (ε / 2), Metric.closedBall_mem_nhds _ (by linarith),
      fun _ => M, ?_, Eventually.of_forall fun θ k hk => ?_⟩
    · have : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) b)) :=
        Real.isFiniteMeasure_restrict_Ioc _ _
      exact integrable_const M
    · have := hM (k, Real.sin θ ^ 2) ⟨hk, sq_nonneg _, Real.sin_sq_le_one θ⟩
      simpa using this

/-- The principal branch of `K(k)` is holomorphic off the cuts `(-∞, -1] ∪ [1, ∞)`, i.e. on
`{k | 1 - k² ∈ ℂ \ (-∞, 0]}` (DLMF §19.2(ii)). -/
theorem differentiableOn_completeEllipticK :
    DifferentiableOn ℂ completeEllipticK {k | 1 - k ^ 2 ∈ slitPlane} :=
  differentiableOn_integral_cpow _ _

/-- The principal branch of `E(k)` is holomorphic off the cuts `(-∞, -1] ∪ [1, ∞)`, i.e. on
`{k | 1 - k² ∈ ℂ \ (-∞, 0]}` (DLMF §19.2(ii)). -/
theorem differentiableOn_completeEllipticE :
    DifferentiableOn ℂ completeEllipticE {k | 1 - k ^ 2 ∈ slitPlane} := by
  have h : completeEllipticE = fun k : ℂ => ∫ θ in (0 : ℝ)..(π / 2),
      (1 - k ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ (1 / 2 : ℂ) := funext completeEllipticE_eq_integral
  rw [h]; exact differentiableOn_integral_cpow _ _

/-- DLMF §19.2(ii): the principal branches of `K(k)` and `E(k)` are holomorphic off
the cuts `(-∞, -1] ∪ [1, ∞)`, i.e. on `{k | 1 - k² ∈ ℂ \ (-∞, 0]}`. -/
@[dlmf 19.2.ii]
theorem differentiableOn_completeEllipticK_completeEllipticE :
    DifferentiableOn ℂ completeEllipticK {k | 1 - k ^ 2 ∈ slitPlane} ∧
      DifferentiableOn ℂ completeEllipticE {k | 1 - k ^ 2 ∈ slitPlane} :=
  ⟨differentiableOn_completeEllipticK, differentiableOn_completeEllipticE⟩

end DLMF.EllipticIntegrals
