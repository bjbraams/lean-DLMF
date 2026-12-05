/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Meromorphic.Basic
public import DLMF.Painleve.Basic.Equations
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The Painlevé equations: elliptic form and Painlevé property (DLMF §32.2)

The elliptic form of `PVI` and the Painlevé property of the Painlevé equations, in the DLMF
normalization.

## Main results

* `IsPainleveVIOn.elliptic_form`: the elliptic form of `PVI` (DLMF 32.2.13–32.2.14).
* `IsPainleveIOn.exists_meromorphic`, `IsPainleveIIOn.exists_meromorphic`,
  `IsPainleveIVOn.exists_meromorphic`, `IsPainleveIIIOn.exists_meromorphic_exp`,
  `IsPainleveVOn.exists_meromorphic_exp`: the Painlevé property (DLMF §32.2(i)).

## Implementation notes

For `PIII` and `PV`, with their fixed singularity at `0`, the Painlevé property is stated for
`t ↦ w(eᵗ)`. The other §32.2 results (renormalizations, alternative and symmetric forms, the
coalescence cascade) are in `DLMF.Painleve.Basic.Transformations` and
`DLMF.Painleve.Basic.Coalescence`.

The elliptic form is proved by the substitution `s = u²`, which turns `Φ` into
`∫₀¹ -2w/√(w(w - u²)(w - u²z)) du` with a bounded integrand, two differentiations under the
integral sign, and the Picard–Fuchs identity `z(1-z)∂²g + (1-2z)∂g - g/4 = ∂ᵤE` for an explicit
boundary term `E` vanishing at `u = 0` (helpers in the namespace `DLMF.Painleve.EllipticForm`).
-/

public noncomputable section

open Set Filter Complex
open scoped Topology Interval

namespace DLMF.Painleve

namespace EllipticForm

/-- The principal power `(x * c) ^ y` splits off a positive real factor `c`. -/
theorem mul_ofReal_cpow {x : ℂ} (hx : x ≠ 0) {c : ℝ} (hc : 0 < c) (y : ℂ) :
    (x * c) ^ y = x ^ y * (c : ℂ) ^ y := by
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero hx hc'), cpow_def_of_ne_zero hx,
    cpow_def_of_ne_zero hc', log_mul_ofReal c hc x hx, ← exp_add, ofReal_log hc.le]
  ring_nf

/-- The square of the principal square root. -/
theorem cpow_half_sq (x : ℂ) : (x ^ (1 / 2 : ℂ)) ^ 2 = x := by
  rw [one_div]; exact cpow_ofNat_inv_pow x 2

/-- The principal square root of a nonzero number is nonzero. -/
theorem cpow_half_ne_zero {x : ℂ} (hx : x ≠ 0) : x ^ (1 / 2 : ℂ) ≠ 0 := by
  intro h
  have := cpow_half_sq x
  rw [h] at this
  exact hx (by simpa using this.symm)

/-- Derivative of `N / (√A)ᵏ⁺¹` along a curve where `A` stays in the slit plane. -/
theorem hasDerivAt_div_sqrt_pow {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {N A : 𝕜 → ℂ} {N' A' : ℂ} {x : 𝕜} (hN : HasDerivAt N N' x) (hA : HasDerivAt A A' x)
    (hs : A x ∈ slitPlane) (k : ℕ) :
    HasDerivAt (fun t => N t / (A t ^ (1 / 2 : ℂ)) ^ (k + 1))
      ((N' * A x - (k + 1) / 2 * N x * A') / (A x ^ (1 / 2 : ℂ)) ^ (k + 3)) x := by
  have hr0 : A x ^ (1 / 2 : ℂ) ≠ 0 := cpow_half_ne_zero (slitPlane_ne_zero hs)
  have hr : HasDerivAt (fun t => A t ^ (1 / 2 : ℂ))
      ((1 / 2 : ℂ) * A x ^ ((1 / 2 : ℂ) - 1) * A') x :=
    (Complex.hasStrictDerivAt_cpow_const hs).hasDerivAt.comp x hA
  have he : A x ^ ((1 / 2 : ℂ) - 1) = (A x ^ (1 / 2 : ℂ))⁻¹ := by
    rw [show (1 / 2 : ℂ) - 1 = -(1 / 2) by norm_num, cpow_neg]
  rw [he] at hr
  refine (hN.div ((hasDerivAt_pow (k + 1) _).comp x hr) (pow_ne_zero _ hr0)).congr_deriv ?_
  simp only [Function.comp_apply]
  have hsq := cpow_half_sq (A x)
  set r := A x ^ (1 / 2 : ℂ)
  rw [← hsq]
  field_simp
  push_cast
  ring

/-- The cubic `x (x - s)(x - s z)`; for `s = u²` and `x = w(z)` it is `u⁶ P(w/u²)` with
`P(t) = t (t - 1)(t - z)`. -/
def cubic (x z s : ℂ) : ℂ := x * (x - s) * (x - s * z)

/-- The `z`-derivative of `cubic (w z) z s`, with `p = w'(z)`. -/
def cubicDz (x p z s : ℂ) : ℂ :=
  p * (x - s) * (x - s * z) + x * p * (x - s * z) + x * (x - s) * (p - s)

/-- The `v`-derivative of `cubic x z (v ^ 2)`. -/
def cubicDv (x z v : ℂ) : ℂ := -2 * v * x * (x * z + x - 2 * v ^ 2 * z)

/-- The numerator of the first `z`-derivative of the integrand. -/
def num1 (x p z s : ℂ) : ℂ := x * (-p * s ^ 2 * z + p * x ^ 2 + s ^ 2 * x - s * x ^ 2)

/-- The `z`-derivative of `num1 (w z) (w' z) z s`, with `q = w''(z)`. -/
def num1Dz (x p q z s : ℂ) : ℂ :=
  -p ^ 2 * s ^ 2 * z + 3 * p ^ 2 * x ^ 2 + p * s ^ 2 * x - 3 * p * s * x ^ 2 -
    q * s ^ 2 * x * z + q * x ^ 3

/-- The numerator of the second `z`-derivative of the integrand. -/
def num2 (x p q z s : ℂ) : ℂ :=
  num1Dz x p q z s * cubic x z s - 3 / 2 * num1 x p z s * cubicDz x p z s

/-- Coefficient of `s⁰` in the boundary numerator. -/
def bdry0 (x p q z : ℂ) : ℂ :=
  x ^ 2 * (3 * p ^ 2 * z ^ 2 - 3 * p ^ 2 * z - 4 * p * x * z + 2 * p * x - 2 * q * x * z ^ 2 +
    2 * q * x * z + x ^ 2)

/-- Coefficient of `s¹` in the boundary numerator. -/
def bdry1 (x p q z : ℂ) : ℂ :=
  -2 * x * (p ^ 2 * z ^ 3 - p ^ 2 * z - p * x * z ^ 2 - 2 * p * x * z + p * x - q * x * z ^ 3 +
    q * x * z + x ^ 2)

/-- Coefficient of `s²` in the boundary numerator. -/
def bdry2 (x p q z : ℂ) : ℂ :=
  p ^ 2 * z ^ 3 - p ^ 2 * z ^ 2 - 2 * p * x * z ^ 2 - 2 * q * x * z ^ 3 + 2 * q * x * z ^ 2 +
    x ^ 2

/-- The numerator `v M / 2` of the boundary term `E = v M / (2 r³)`. -/
def eNum (x p q z v : ℂ) : ℂ :=
  v * (bdry2 x p q z * (v ^ 2) ^ 2 + bdry1 x p q z * v ^ 2 + bdry0 x p q z) / 2

/-- The `v`-derivative of `eNum`. -/
def eNumDv (x p q z v : ℂ) : ℂ :=
  (bdry2 x p q z * (v ^ 2) ^ 2 + bdry1 x p q z * v ^ 2 + bdry0 x p q z) / 2 +
    v * ((2 * bdry2 x p q z * v ^ 2 + bdry1 x p q z) * (2 * v)) / 2

/-- The Picard–Fuchs identity for the integrand, in polynomial form. -/
theorem picardFuchs_poly (x p q z v : ℂ) :
    z * (1 - z) * num2 x p q z (v ^ 2) + (1 - 2 * z) * num1 x p z (v ^ 2) * cubic x z (v ^ 2) +
        x / 2 * cubic x z (v ^ 2) ^ 2 =
      eNumDv x p q z v * cubic x z (v ^ 2) - 3 / 2 * eNum x p q z v * cubicDv x z v := by
  simp only [num2, num1, num1Dz, cubic, cubicDz, cubicDv, eNum, eNumDv, bdry0, bdry1, bdry2]
  ring

/-- `P(x/s) = cubic x z s / s³` for the cubic `P(t) = t (t - 1)(t - z)`. -/
theorem ray_cubic_eq {x z : ℂ} {u : ℝ} (hu : 0 < u) :
    (x / ((u ^ 2 : ℝ) : ℂ)) * (x / ((u ^ 2 : ℝ) : ℂ) - 1) * (x / ((u ^ 2 : ℝ) : ℂ) - z) =
      cubic x z ((u : ℂ) ^ 2) * (((u ^ 6)⁻¹ : ℝ) : ℂ) := by
  have hu' : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
  simp only [cubic]
  push_cast
  field_simp

/-- Along the ray, the slit-plane condition passes from `P(x/s)` to `cubic x z s`. -/
theorem cubic_mem_slitPlane {x z : ℂ} {u : ℝ} (hu : 0 < u)
    (h : (x / ((u ^ 2 : ℝ) : ℂ)) * (x / ((u ^ 2 : ℝ) : ℂ) - 1) * (x / ((u ^ 2 : ℝ) : ℂ) - z) ∈
      slitPlane) :
    cubic x z ((u : ℂ) ^ 2) ∈ slitPlane := by
  rw [ray_cubic_eq hu, mem_slitPlane_iff, re_mul_ofReal, im_mul_ofReal] at h
  have hc : 0 < (u ^ 6)⁻¹ := by positivity
  rw [mem_slitPlane_iff]
  rcases h with h | h
  · left; exact pos_of_mul_pos_left h hc.le
  · right; exact left_ne_zero_of_mul h

/-- After the substitution `s = u²`, the integrand of `Φ` becomes `2x / √(cubic x z u²)`. -/
theorem ray_integrand_eq {x z : ℂ} {u : ℝ} (hu : 0 < u) (hx : cubic x z ((u : ℂ) ^ 2) ≠ 0) :
    (2 * u) • ((x / ((u ^ 2 : ℝ) : ℂ) ^ 2) / ((x / ((u ^ 2 : ℝ) : ℂ)) *
      (x / ((u ^ 2 : ℝ) : ℂ) - 1) * (x / ((u ^ 2 : ℝ) : ℂ) - z)) ^ (1 / 2 : ℂ)) =
      2 * x / cubic x z ((u : ℂ) ^ 2) ^ (1 / 2 : ℂ) := by
  have hc : (0 : ℝ) < (u ^ 6)⁻¹ := by positivity
  have hroot : ((((u ^ 6)⁻¹ : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = (((u ^ 3)⁻¹ : ℝ) : ℂ) := by
    have h1 : (1 / 2 : ℂ) = (((2 : ℕ) : ℝ)⁻¹ : ℝ) := by push_cast; ring
    rw [h1, ← ofReal_cpow hc.le, show (u ^ 6)⁻¹ = ((u ^ 3)⁻¹) ^ 2 by ring,
      Real.pow_rpow_inv_natCast (by positivity) (by norm_num)]
  have hr0 := cpow_half_ne_zero hx
  have hu' : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
  rw [ray_cubic_eq hu, mul_ofReal_cpow hx hc, hroot, real_smul]
  push_cast
  field_simp

/-- The `z`-derivative of `cubic (w z) z s`. -/
theorem hasDerivAt_cubic_z {w : ℂ → ℂ} {p z : ℂ} (hw : HasDerivAt w p z) (s : ℂ) :
    HasDerivAt (fun z => cubic (w z) z s) (cubicDz (w z) p z s) z := by
  simp only [cubic, cubicDz]
  exact ((hw.mul (hw.sub_const s)).mul (hw.sub ((hasDerivAt_id z).const_mul s))).congr_deriv
    (by simp only [id, Pi.mul_apply, Pi.sub_apply]; ring)

/-- The `z`-derivative of `num1 (w z) (w' z) z s`. -/
theorem hasDerivAt_num1_z {w w' : ℂ → ℂ} {p q z : ℂ} (hw : HasDerivAt w p z)
    (hp : HasDerivAt w' q z) (hpw : w' z = p) (s : ℂ) :
    HasDerivAt (fun z => num1 (w z) (w' z) z s) (num1Dz (w z) p q z s) z := by
  simp only [num1, num1Dz]
  have h := hw.mul (((((hp.neg.mul_const (s ^ 2)).mul (hasDerivAt_id z)).add
    (hp.mul (hw.pow 2))).add ((hw.const_mul (s ^ 2)))).sub ((hw.pow 2).const_mul s))
  refine h.congr_deriv ?_
  simp only [id, hpw, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.pow_apply]
  push_cast
  ring

/-- The `v`-derivative of `cubic x z (v ^ 2)`. -/
theorem hasDerivAt_cubic_v (x z v : ℂ) :
    HasDerivAt (fun v => cubic x z (v ^ 2)) (cubicDv x z v) v := by
  simp only [cubic, cubicDv]
  have hs := (hasDerivAt_id v).pow 2
  exact (((hs.const_sub x).const_mul x).mul ((hs.mul_const z).const_sub x)).congr_deriv
    (by simp only [id, Pi.pow_apply]; push_cast; ring)

/-- The `v`-derivative of `eNum`. -/
theorem hasDerivAt_eNum_v (x p q z v : ℂ) :
    HasDerivAt (fun v => eNum x p q z v) (eNumDv x p q z v) v := by
  simp only [eNum, eNumDv]
  have hs := (hasDerivAt_id v).pow 2
  have hM := (((hs.pow 2).const_mul (bdry2 x p q z)).add (hs.const_mul (bdry1 x p q z))).add_const
    (bdry0 x p q z)
  exact (((hasDerivAt_id v).mul hM).div_const 2).congr_deriv
    (by simp only [id, Pi.add_apply, Pi.pow_apply]; push_cast; ring)

/-- A quotient `N / (√A)ᵏ` with `N`, `A` continuous and `A ≠ 0` on a compact set is bounded there,
whatever the branch of the square root. -/
theorem exists_bound_div_sqrt_pow {α : Type*} [TopologicalSpace α] {K : Set α} (hK : IsCompact K)
    {N A : α → ℂ} (hN : ContinuousOn N K) (hA : ContinuousOn A K) (hA0 : ∀ a ∈ K, A a ≠ 0)
    (k : ℕ) : ∃ M, ∀ a ∈ K, ‖N a / (A a ^ (1 / 2 : ℂ)) ^ k‖ ≤ M := by
  have hnorm : ∀ a, ‖N a / (A a ^ (1 / 2 : ℂ)) ^ k‖ = ‖N a‖ / (‖A a‖ ^ (1 / 2 : ℝ)) ^ k := by
    intro a
    rw [norm_div, norm_pow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      norm_cpow_real]
  have hc : ContinuousOn (fun a => ‖N a‖ / (‖A a‖ ^ (1 / 2 : ℝ)) ^ k) K :=
    hN.norm.div ((hA.norm.rpow_const fun _ _ => Or.inr (by norm_num)).pow k) fun a ha =>
      pow_ne_zero _ (Real.rpow_pos_of_pos (norm_pos_iff.2 (hA0 a ha)) _).ne'
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  exact ⟨C, fun a ha => by
    rw [hnorm]; exact (Real.le_norm_self _).trans (hC a ha)⟩

/-- A function continuous and bounded on `(0, 1]` is interval integrable on `[0, 1]`. -/
theorem intervalIntegrable_of_bound {f : ℝ → ℂ} {M : ℝ} (hf : ContinuousOn f (Ioc 0 1))
    (hb : ∀ t ∈ Ioc (0 : ℝ) 1, ‖f t‖ ≤ M) : IntervalIntegrable f MeasureTheory.volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Ioc (0 : ℝ) 1)) :=
    MeasureTheory.isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  exact MeasureTheory.Integrable.of_bound (hf.aestronglyMeasurable measurableSet_Ioc) M
    ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hb))

/-- Differentiation under the integral sign over `(0, 1]` with constant bounds. -/
theorem hasDerivAt_integral_of_bound {F F' : ℂ → ℝ → ℂ} {x₀ : ℂ} {ε M : ℝ} (hε : 0 < ε)
    (hF : ∀ x ∈ Metric.ball x₀ ε, ContinuousOn (F x) (Ioc 0 1))
    (hF' : ContinuousOn (F' x₀) (Ioc 0 1))
    (hFb : ∀ t ∈ Ioc (0 : ℝ) 1, ‖F x₀ t‖ ≤ M)
    (hF'b : ∀ x ∈ Metric.ball x₀ ε, ∀ t ∈ Ioc (0 : ℝ) 1, ‖F' x t‖ ≤ M)
    (hd : ∀ x ∈ Metric.ball x₀ ε, ∀ t ∈ Ioc (0 : ℝ) 1,
      HasDerivAt (fun x => F x t) (F' x t) x) :
    HasDerivAt (fun x => ∫ t in (0 : ℝ)..1, F x t) (∫ t in (0 : ℝ)..1, F' x₀ t) x₀ := by
  have hI : Ι (0 : ℝ) 1 = Ioc 0 1 := uIoc_of_le zero_le_one
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => M)
    (Metric.ball_mem_nhds x₀ hε) ?_ (intervalIntegrable_of_bound (hF x₀ (Metric.mem_ball_self hε))
      hFb) ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [Metric.ball_mem_nhds x₀ hε] with x hx
    rw [hI]; exact (hF x hx).aestronglyMeasurable measurableSet_Ioc
  · rw [hI]; exact hF'.aestronglyMeasurable measurableSet_Ioc
  · exact Eventually.of_forall fun t ht x hx => hF'b x hx t (hI ▸ ht)
  · exact Eventually.of_forall fun t ht x hx => hd x hx t (hI ▸ ht)

/-- The square root `√(cubic (w z) z u²)` along the ray. -/
def sqrtCubic (w : ℂ → ℂ) (z : ℂ) (u : ℝ) : ℂ := cubic (w z) z ((u : ℂ) ^ 2) ^ (1 / 2 : ℂ)

/-- The integrand of `Φ` after the substitution `s = u²`. -/
def integrand0 (w : ℂ → ℂ) (z : ℂ) (u : ℝ) : ℂ := -2 * w z / sqrtCubic w z u ^ 1

/-- The first `z`-derivative of `integrand0`. -/
def integrand1 (w : ℂ → ℂ) (z : ℂ) (u : ℝ) : ℂ :=
  num1 (w z) (deriv w z) z ((u : ℂ) ^ 2) / sqrtCubic w z u ^ 3

/-- The second `z`-derivative of `integrand0`. -/
def integrand2 (w : ℂ → ℂ) (z : ℂ) (u : ℝ) : ℂ :=
  num2 (w z) (deriv w z) (deriv (deriv w) z) z ((u : ℂ) ^ 2) / sqrtCubic w z u ^ 5

/-- The boundary term `E(u)` whose `u`-derivative is the Picard–Fuchs operator applied to the
integrand. -/
def boundary (w : ℂ → ℂ) (z : ℂ) (u : ℝ) : ℂ :=
  eNum (w z) (deriv w z) (deriv (deriv w) z) z u / sqrtCubic w z u ^ 3

/-- The `u`-derivative of `boundary`. -/
def boundaryDeriv (w : ℂ → ℂ) (z : ℂ) (u : ℝ) : ℂ :=
  (eNumDv (w z) (deriv w z) (deriv (deriv w) z) z u * cubic (w z) z ((u : ℂ) ^ 2) -
    3 / 2 * eNum (w z) (deriv w z) (deriv (deriv w) z) z u * cubicDv (w z) z u) /
    sqrtCubic w z u ^ 5

/-- `integrand1` is the `z`-derivative of `integrand0`. -/
theorem hasDerivAt_integrand0 {w : ℂ → ℂ} {z : ℂ} {u : ℝ} (hw : HasDerivAt w (deriv w z) z)
    (hs : cubic (w z) z ((u : ℂ) ^ 2) ∈ slitPlane) :
    HasDerivAt (fun z => integrand0 w z u) (integrand1 w z u) z := by
  have h := hasDerivAt_div_sqrt_pow (hw.const_mul (-2)) (hasDerivAt_cubic_z hw ((u : ℂ) ^ 2))
    hs 0
  refine h.congr_deriv ?_
  simp only [integrand1, sqrtCubic, num1, cubic, cubicDz]
  push_cast
  ring

/-- `integrand2` is the `z`-derivative of `integrand1`. -/
theorem hasDerivAt_integrand1 {w : ℂ → ℂ} {z : ℂ} {u : ℝ} (hw : HasDerivAt w (deriv w z) z)
    (hp : HasDerivAt (deriv w) (deriv (deriv w) z) z)
    (hs : cubic (w z) z ((u : ℂ) ^ 2) ∈ slitPlane) :
    HasDerivAt (fun z => integrand1 w z u) (integrand2 w z u) z := by
  have h := hasDerivAt_div_sqrt_pow (hasDerivAt_num1_z hw hp rfl ((u : ℂ) ^ 2))
    (hasDerivAt_cubic_z hw ((u : ℂ) ^ 2)) hs 2
  refine h.congr_deriv ?_
  simp only [integrand2, sqrtCubic, num2]
  push_cast
  ring

/-- `boundaryDeriv` is the `u`-derivative of `boundary`. -/
theorem hasDerivAt_boundary {w : ℂ → ℂ} {z : ℂ} {u : ℝ}
    (hs : cubic (w z) z ((u : ℂ) ^ 2) ∈ slitPlane) :
    HasDerivAt (boundary w z) (boundaryDeriv w z u) u := by
  have h := hasDerivAt_div_sqrt_pow
    ((hasDerivAt_eNum_v (w z) (deriv w z) (deriv (deriv w) z) z u).comp_ofReal)
    ((hasDerivAt_cubic_v (w z) z u).comp_ofReal) hs 2
  refine h.congr_deriv ?_
  simp only [boundaryDeriv, sqrtCubic]
  push_cast
  ring

/-- The Picard–Fuchs identity for the integrand: `z(1-z)∂²g + (1-2z)∂g - g/4 = ∂ᵤE`. -/
theorem picardFuchs_integrand {w : ℂ → ℂ} {z : ℂ} {u : ℝ}
    (h0 : cubic (w z) z ((u : ℂ) ^ 2) ≠ 0) :
    z * (1 - z) * integrand2 w z u + (1 - 2 * z) * integrand1 w z u - integrand0 w z u / 4 =
      boundaryDeriv w z u := by
  have hr0 : sqrtCubic w z u ≠ 0 := cpow_half_ne_zero h0
  have hsq : sqrtCubic w z u ^ 2 = cubic (w z) z ((u : ℂ) ^ 2) := cpow_half_sq _
  have key := picardFuchs_poly (w z) (deriv w z) (deriv (deriv w) z) z u
  rw [← hsq] at key
  simp only [integrand0, integrand1, integrand2, boundaryDeriv]
  rw [← hsq]
  set r := sqrtCubic w z u
  calc _ = (z * (1 - z) * num2 (w z) (deriv w z) (deriv (deriv w) z) z ((u : ℂ) ^ 2) +
        (1 - 2 * z) * num1 (w z) (deriv w z) z ((u : ℂ) ^ 2) * r ^ 2 + w z / 2 * (r ^ 2) ^ 2) /
        r ^ 5 := by field_simp; ring
    _ = _ := by rw [key]

/-- At `u = 1`, the boundary term, with `w''` given by `PVI`, is the right side of DLMF 32.2.13. -/
theorem boundary_one_eq {α β γ δ x p z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hx0 : x ≠ 0)
    (hx1 : x ≠ 1) (hxz : x ≠ z) :
    z * (1 - z) * (eNum x p (painleveVIRhs α β γ δ z x p) z 1 /
        (cubic x z ((1 : ℂ) ^ 2) ^ (1 / 2 : ℂ)) ^ 3) =
      (x * (x - 1) * (x - z)) ^ (1 / 2 : ℂ) *
        (α + β * z / x ^ 2 + γ * (z - 1) / (x - 1) ^ 2 +
          (δ - 1 / 2) * z * (z - 1) / (x - z) ^ 2) := by
  have hc : cubic x z ((1 : ℂ) ^ 2) = x * (x - 1) * (x - z) := by simp only [cubic]; ring
  rw [hc]
  have hP : x * (x - 1) * (x - z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hx0 (sub_ne_zero.2 hx1)) (sub_ne_zero.2 hxz)
  have hr0 := cpow_half_ne_zero hP
  have hsq := cpow_half_sq (x * (x - 1) * (x - z))
  set r := (x * (x - 1) * (x - z)) ^ (1 / 2 : ℂ)
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.2 hz1
  have hx1' : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  have hxz' : x - z ≠ 0 := sub_ne_zero.2 hxz
  have h3 : r ^ 3 = r * (x * (x - 1) * (x - z)) := by rw [← hsq]; ring
  rw [h3]
  simp only [eNum, bdry0, bdry1, bdry2, painleveVIRhs]
  field_simp
  rw [hsq]
  ring

/-- Continuity on `(0, 1]` of a quotient by a power of `sqrtCubic`. -/
theorem continuousOn_div_sqrtCubic {w : ℂ → ℂ} {z : ℂ}
    (hs : ∀ u ∈ Ioc (0 : ℝ) 1, cubic (w z) z ((u : ℂ) ^ 2) ∈ slitPlane) {N : ℝ → ℂ}
    (hN : Continuous N) (k : ℕ) :
    ContinuousOn (fun u => N u / sqrtCubic w z u ^ k) (Ioc 0 1) := by
  intro u hu
  have hc : Continuous fun u : ℝ => cubic (w z) z ((u : ℂ) ^ 2) := by
    simp only [cubic]; fun_prop
  have hr : ContinuousAt (sqrtCubic w z) u :=
    ContinuousAt.comp (g := fun x : ℂ => x ^ (1 / 2 : ℂ))
      (f := fun u : ℝ => cubic (w z) z ((u : ℂ) ^ 2))
      (Complex.hasStrictDerivAt_cpow_const (hs u hu)).hasDerivAt.continuousAt hc.continuousAt
  exact (hN.continuousAt.div (hr.pow k)
    (pow_ne_zero _ (cpow_half_ne_zero (slitPlane_ne_zero (hs u hu))))).continuousWithinAt

/-- Uniform bounds for the three integrands near a point of `U`. -/
theorem exists_bound_integrands {w : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hw : ∀ z ∈ U, HasDerivAt w (deriv w z) z)
    (hp : ∀ z ∈ U, HasDerivAt (deriv w) (deriv (deriv w) z) z)
    (hqc : ContinuousOn (deriv (deriv w)) U)
    (hne : ∀ z ∈ U, ∀ u ∈ Icc (0 : ℝ) 1, cubic (w z) z ((u : ℂ) ^ 2) ≠ 0)
    {z₁ : ℂ} (hz₁ : z₁ ∈ U) :
    ∃ ε > 0, ∃ M, Metric.ball z₁ ε ⊆ U ∧ ∀ z ∈ Metric.ball z₁ ε, ∀ u ∈ Ioc (0 : ℝ) 1,
      ‖integrand0 w z u‖ ≤ M ∧ ‖integrand1 w z u‖ ≤ M ∧ ‖integrand2 w z u‖ ≤ M := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU z₁ hz₁
  set K : Set (ℂ × ℝ) := Metric.closedBall z₁ (ε / 2) ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hKU : ∀ a ∈ K, a.1 ∈ U := fun a ha =>
    hball (Metric.closedBall_subset_ball (half_lt_self hε) ha.1)
  have hwc : ContinuousOn w U := fun z hz => (hw z hz).continuousAt.continuousWithinAt
  have hpc : ContinuousOn (deriv w) U := fun z hz => (hp z hz).continuousAt.continuousWithinAt
  have hKU' : MapsTo (fun a : ℂ × ℝ => a.1) K U := hKU
  have hA : ContinuousOn (fun a : ℂ × ℝ => cubic (w a.1) a.1 ((a.2 : ℂ) ^ 2)) K := by
    simp only [cubic]; fun_prop (disch := exact hKU')
  have hA0 : ∀ a ∈ K, cubic (w a.1) a.1 ((a.2 : ℂ) ^ 2) ≠ 0 := fun a ha =>
    hne a.1 (hKU a ha) a.2 ha.2
  have hN0 : ContinuousOn (fun a : ℂ × ℝ => -2 * w a.1) K := by
    fun_prop (disch := exact hKU')
  have hN1 : ContinuousOn (fun a : ℂ × ℝ => num1 (w a.1) (deriv w a.1) a.1 ((a.2 : ℂ) ^ 2)) K := by
    simp only [num1]; fun_prop (disch := exact hKU')
  have hN2 : ContinuousOn (fun a : ℂ × ℝ =>
      num2 (w a.1) (deriv w a.1) (deriv (deriv w) a.1) a.1 ((a.2 : ℂ) ^ 2)) K := by
    simp only [num2, num1, num1Dz, cubic, cubicDz]; fun_prop (disch := exact hKU')
  obtain ⟨M0, hM0⟩ := exists_bound_div_sqrt_pow hK hN0 hA hA0 1
  obtain ⟨M1, hM1⟩ := exists_bound_div_sqrt_pow hK hN1 hA hA0 3
  obtain ⟨M2, hM2⟩ := exists_bound_div_sqrt_pow hK hN2 hA hA0 5
  refine ⟨ε / 2, half_pos hε, max M0 (max M1 M2),
    (Metric.ball_subset_ball (half_le_self hε.le)).trans hball, fun z hz u hu => ?_⟩
  have ha : (z, u) ∈ K := ⟨Metric.ball_subset_closedBall hz, Ioc_subset_Icc_self hu⟩
  exact ⟨(hM0 _ ha).trans (le_max_left _ _),
    (hM1 _ ha).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hM2 _ ha).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- The substitution `s = u²` in the integral defining `Φ`. -/
theorem integral_ray_eq {x z : ℂ} (hx : ∀ u ∈ Ioc (0 : ℝ) 1, cubic x z ((u : ℂ) ^ 2) ≠ 0) :
    -∫ s in (0 : ℝ)..1, (x / (s : ℂ) ^ 2) / ((x / s) * (x / s - 1) * (x / s - z)) ^ (1 / 2 : ℂ) =
      ∫ u in (0 : ℝ)..1, -2 * x / (cubic x z ((u : ℂ) ^ 2) ^ (1 / 2 : ℂ)) ^ 1 := by
  have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (a := 0) (b := 1)
    (f := fun u : ℝ => u ^ 2) (f' := fun u => 2 * u)
    (g := fun s : ℝ => (x / (s : ℂ) ^ 2) / ((x / s) * (x / s - 1) * (x / s - z)) ^ (1 / 2 : ℂ))
    (continuous_pow 2).continuousOn
    (fun u _ => by simpa [mul_comm] using hasDerivAt_pow 2 u)
    (fun u hu => by
      simp only [min_eq_left zero_le_one, max_eq_right zero_le_one] at hu; linarith [hu.1])
  simp only [Function.comp_apply] at hsub
  rw [zero_pow two_ne_zero, one_pow] at hsub
  rw [← hsub, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu => ?_)
  rw [uIoc_of_le zero_le_one] at hu
  rw [ray_integrand_eq hu.1 (hx u hu)]
  ring

section Integrals

variable {w : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hw : ∀ z ∈ U, HasDerivAt w (deriv w z) z)
    (hp : ∀ z ∈ U, HasDerivAt (deriv w) (deriv (deriv w) z) z)
    (hqc : ContinuousOn (deriv (deriv w)) U)
    (hslit : ∀ z ∈ U, ∀ u ∈ Ioc (0 : ℝ) 1, cubic (w z) z ((u : ℂ) ^ 2) ∈ slitPlane)
    (hne : ∀ z ∈ U, ∀ u ∈ Icc (0 : ℝ) 1, cubic (w z) z ((u : ℂ) ^ 2) ≠ 0)
include hslit

/-- Continuity of `integrand0` in `u` on `(0, 1]`. -/
theorem continuousOn_integrand0 {z : ℂ} (hz : z ∈ U) :
    ContinuousOn (integrand0 w z) (Ioc 0 1) :=
  continuousOn_div_sqrtCubic (hslit z hz) continuous_const 1

/-- Continuity of `integrand1` in `u` on `(0, 1]`. -/
theorem continuousOn_integrand1 {z : ℂ} (hz : z ∈ U) :
    ContinuousOn (integrand1 w z) (Ioc 0 1) :=
  continuousOn_div_sqrtCubic (hslit z hz) (by simp only [num1]; fun_prop) 3

/-- Continuity of `integrand2` in `u` on `(0, 1]`. -/
theorem continuousOn_integrand2 {z : ℂ} (hz : z ∈ U) :
    ContinuousOn (integrand2 w z) (Ioc 0 1) :=
  continuousOn_div_sqrtCubic (hslit z hz)
    (by simp only [num2, num1, num1Dz, cubic, cubicDz]; fun_prop) 5

include hU hw hp hqc hne

/-- The first two `z`-derivatives of `∫₀¹ integrand0` are computed under the integral sign, and
the three integrands are integrable. -/
theorem hasDerivAt_integrals {z₁ : ℂ} (hz₁ : z₁ ∈ U) :
    HasDerivAt (fun z => ∫ u in (0 : ℝ)..1, integrand0 w z u)
        (∫ u in (0 : ℝ)..1, integrand1 w z₁ u) z₁ ∧
      HasDerivAt (fun z => ∫ u in (0 : ℝ)..1, integrand1 w z u)
        (∫ u in (0 : ℝ)..1, integrand2 w z₁ u) z₁ ∧
      IntervalIntegrable (integrand0 w z₁) MeasureTheory.volume 0 1 ∧
      IntervalIntegrable (integrand1 w z₁) MeasureTheory.volume 0 1 ∧
      IntervalIntegrable (integrand2 w z₁) MeasureTheory.volume 0 1 := by
  obtain ⟨ε, hε, M, hsub, hM⟩ := exists_bound_integrands hU hw hp hqc hne hz₁
  have h₁ := Metric.mem_ball_self hε (x := z₁)
  refine ⟨hasDerivAt_integral_of_bound hε
      (fun z hz => continuousOn_integrand0 hslit (hsub hz)) (continuousOn_integrand1 hslit hz₁)
      (fun u hu => (hM z₁ h₁ u hu).1) (fun z hz u hu => (hM z hz u hu).2.1)
      (fun z hz u hu => hasDerivAt_integrand0 (hw z (hsub hz)) (hslit z (hsub hz) u hu)),
    hasDerivAt_integral_of_bound hε
      (fun z hz => continuousOn_integrand1 hslit (hsub hz)) (continuousOn_integrand2 hslit hz₁)
      (fun u hu => (hM z₁ h₁ u hu).2.1) (fun z hz u hu => (hM z hz u hu).2.2)
      (fun z hz u hu => hasDerivAt_integrand1 (hw z (hsub hz)) (hp z (hsub hz))
        (hslit z (hsub hz) u hu)),
    intervalIntegrable_of_bound (continuousOn_integrand0 hslit hz₁)
      (fun u hu => (hM z₁ h₁ u hu).1),
    intervalIntegrable_of_bound (continuousOn_integrand1 hslit hz₁)
      (fun u hu => (hM z₁ h₁ u hu).2.1),
    intervalIntegrable_of_bound (continuousOn_integrand2 hslit hz₁)
      (fun u hu => (hM z₁ h₁ u hu).2.2)⟩

end Integrals

section Boundary

variable {w : ℂ → ℂ} {U : Set ℂ}
    (hslit : ∀ z ∈ U, ∀ u ∈ Ioc (0 : ℝ) 1, cubic (w z) z ((u : ℂ) ^ 2) ∈ slitPlane)
    (hne : ∀ z ∈ U, ∀ u ∈ Icc (0 : ℝ) 1, cubic (w z) z ((u : ℂ) ^ 2) ≠ 0)
include hslit hne

/-- The boundary term is continuous on `[0, 1]` and vanishes at `0`, although the branch of the
square root may jump at `u = 0`. -/
theorem continuousOn_boundary {z : ℂ} (hz : z ∈ U) : ContinuousOn (boundary w z) (Icc 0 1) := by
  intro u hu
  rcases hu.1.eq_or_lt with h | h
  · subst h
    set x := w z
    set p := deriv w z
    set q := deriv (deriv w) z
    obtain ⟨C, hC⟩ := exists_bound_div_sqrt_pow (K := Icc (0 : ℝ) 1) isCompact_Icc
      (N := fun u : ℝ => (bdry2 x p q z * ((u : ℂ) ^ 2) ^ 2 + bdry1 x p q z * (u : ℂ) ^ 2 +
        bdry0 x p q z) / 2)
      (A := fun u : ℝ => cubic x z ((u : ℂ) ^ 2)) (by fun_prop) (by simp only [cubic]; fun_prop)
      (fun u hu => hne z hz u hu) 3
    have hb0 : boundary w z 0 = 0 := by simp [boundary, eNum]
    have key : ∀ u ∈ Icc (0 : ℝ) 1, ‖boundary w z u‖ ≤ C * |u| := by
      intro u hu
      have hb : boundary w z u = (u : ℂ) * ((bdry2 x p q z * ((u : ℂ) ^ 2) ^ 2 +
          bdry1 x p q z * (u : ℂ) ^ 2 + bdry0 x p q z) / 2 / sqrtCubic w z u ^ 3) := by
        simp only [boundary, eNum]; ring
      rw [hb, norm_mul, norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hC u hu) (abs_nonneg u)
    rw [ContinuousWithinAt, hb0]
    refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall key) ?_
    have ht : Tendsto (fun u : ℝ => C * |u|) (𝓝 0) (𝓝 (C * |0|)) :=
      (continuous_const.mul continuous_abs).tendsto 0
    simpa using ht.mono_left nhdsWithin_le_nhds
  · exact (hasDerivAt_boundary (hslit z hz u ⟨h, hu.2⟩)).continuousAt.continuousWithinAt

/-- The Picard–Fuchs operator applied to `∫₀¹ integrand0` is the boundary term at `u = 1`. -/
theorem integral_picardFuchs {z : ℂ} (hz : z ∈ U)
    (h0 : IntervalIntegrable (integrand0 w z) MeasureTheory.volume 0 1)
    (h1 : IntervalIntegrable (integrand1 w z) MeasureTheory.volume 0 1)
    (h2 : IntervalIntegrable (integrand2 w z) MeasureTheory.volume 0 1) :
    z * (1 - z) * (∫ u in (0 : ℝ)..1, integrand2 w z u) +
        (1 - 2 * z) * (∫ u in (0 : ℝ)..1, integrand1 w z u) -
        (∫ u in (0 : ℝ)..1, integrand0 w z u) / 4 = boundary w z 1 := by
  have h21 := (h2.const_mul (z * (1 - z))).add (h1.const_mul (1 - 2 * z))
  calc _ = ∫ u in (0 : ℝ)..1, (z * (1 - z) * integrand2 w z u +
          (1 - 2 * z) * integrand1 w z u - integrand0 w z u / 4) := by
        rw [intervalIntegral.integral_sub h21 (h0.div_const 4),
          intervalIntegral.integral_add (h2.const_mul _) (h1.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_div]
    _ = boundary w z 1 - boundary w z 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
          (continuousOn_boundary hslit hne hz)
          (fun u hu => (hasDerivAt_boundary (hslit z hz u ⟨hu.1, hu.2.le⟩)).congr_deriv
            (picardFuchs_integrand (hne z hz u ⟨hu.1.le, hu.2.le⟩)).symm)
          (h21.sub (h0.div_const 4))
    _ = boundary w z 1 := by simp [boundary, eNum]

end Boundary

end EllipticForm

open EllipticForm in
/-- DLMF 32.2.13–32.2.14, the elliptic form of `PVI`. With the operator
`I = z(1-z) d²/dz² + (1-2z) d/dz - 1/4` (32.2.14) and
`Φ(z) = ∫_∞^{w(z)} dt/√(t(t-1)(t-z))`, a solution of `PVI` satisfies
`z(1-z) I Φ = √(w(w-1)(w-z)) (α + βz/w² + γ(z-1)/(w-1)² + (δ - 1/2) z(z-1)/(w-z)²)`.

Branch convention (made precise here; DLMF leaves it implicit): the path of integration is the
ray `t = w(z)/s`, `0 < s ≤ 1`, and the square root is the principal one, which is assumed to be
continuous along the ray (the polynomial stays in the slit plane); so
`Φ(z) = -∫₀¹ (w/s²) (P(w/s))^{-1/2} ds` with `P(t) = t(t-1)(t-z)`. -/
@[dlmf 32.2.E13, dlmf 32.2.E14]
theorem IsPainleveVIOn.elliptic_form {α β γ δ : ℂ} {w : ℂ → ℂ} {U : Set ℂ}
    (h : IsPainleveVIOn α β γ δ w U) (hU : IsOpen U)
    (hcut : ∀ z ∈ U, ∀ s : ℝ, 0 < s → s ≤ 1 →
      (w z / s) * (w z / s - 1) * (w z / s - z) ∈ Complex.slitPlane)
    {Φ : ℂ → ℂ}
    (hΦ : ∀ z ∈ U, Φ z = -∫ s in (0 : ℝ)..1, (w z / (s : ℂ) ^ 2) /
      ((w z / s) * (w z / s - 1) * (w z / s - z)) ^ (1 / 2 : ℂ)) :
    ∀ z ∈ U, z * (1 - z) * (z * (1 - z) * deriv (deriv Φ) z + (1 - 2 * z) * deriv Φ z -
        Φ z / 4) =
      (w z * (w z - 1) * (w z - z)) ^ (1 / 2 : ℂ) *
        (α + β * z / w z ^ 2 + γ * (z - 1) / (w z - 1) ^ 2 +
          (δ - 1 / 2) * z * (z - 1) / (w z - z) ^ 2) := by
  intro z₀ hz₀
  have hw : ∀ z ∈ U, HasDerivAt w (deriv w z) z := fun z hz => h.ode.hasDerivAt hz
  have hp : ∀ z ∈ U, HasDerivAt (deriv w) (deriv (deriv w) z) z := fun z hz =>
    (h.ode.hasDerivAt_deriv z hz).differentiableAt.hasDerivAt
  have hqc : ContinuousOn (deriv (deriv w)) U :=
    ((DifferentiableOn.analyticOnNhd (fun z hz => (hw z hz).differentiableAt.differentiableWithinAt)
      hU).deriv.deriv).continuousOn
  have hslit : ∀ z ∈ U, ∀ u ∈ Ioc (0 : ℝ) 1, cubic (w z) z ((u : ℂ) ^ 2) ∈ slitPlane :=
    fun z hz u hu => cubic_mem_slitPlane hu.1
      (hcut z hz (u ^ 2) (pow_pos hu.1 2) (pow_le_one₀ hu.1.le hu.2))
  have hne : ∀ z ∈ U, ∀ u ∈ Icc (0 : ℝ) 1, cubic (w z) z ((u : ℂ) ^ 2) ≠ 0 := by
    intro z hz u hu
    rcases hu.1.eq_or_lt with h0 | h0
    · subst h0
      simpa [cubic] using h.w_ne_zero z hz
    · exact slitPlane_ne_zero (hslit z hz u ⟨h0, hu.2⟩)
  have hG : ∀ z ∈ U, Φ z = ∫ u in (0 : ℝ)..1, integrand0 w z u := fun z hz => by
    rw [hΦ z hz, integral_ray_eq fun u hu => hne z hz u (Ioc_subset_Icc_self hu)]
    rfl
  have hD := fun z (hz : z ∈ U) => hasDerivAt_integrals hU hw hp hqc hslit hne hz
  have hΦ1 : deriv Φ =ᶠ[𝓝 z₀] fun z => ∫ u in (0 : ℝ)..1, integrand1 w z u := by
    filter_upwards [hU.mem_nhds hz₀] with z hz
    have hE : Φ =ᶠ[𝓝 z] fun z => ∫ u in (0 : ℝ)..1, integrand0 w z u := by
      filter_upwards [hU.mem_nhds hz] with y hy using hG y hy
    rw [hE.deriv_eq]
    exact (hD z hz).1.deriv
  obtain ⟨-, hd2, h0, h1, h2⟩ := hD z₀ hz₀
  rw [hΦ1.deriv_eq, hΦ1.eq_of_nhds, hd2.deriv, hG z₀ hz₀,
    integral_picardFuchs hslit hne hz₀ h0 h1 h2, boundary, sqrtCubic,
    (h.ode.hasDerivAt_deriv z₀ hz₀).deriv, ofReal_one]
  exact boundary_one_eq (h.ne_zero z₀ hz₀) (h.ne_one z₀ hz₀) (h.w_ne_zero z₀ hz₀)
    (h.w_ne_one z₀ hz₀) (h.w_ne_self z₀ hz₀)

/-! ## The Painlevé property (§32.2(i)) -/

/-- DLMF §32.2(i): the Painlevé property of `PI` in its global form: every solution on a
connected open set is the restriction of a function meromorphic in the whole plane. -/
@[dlmf 32.2.i]
theorem IsPainleveIOn.exists_meromorphic {w : ℂ → ℂ} {U : Set ℂ} (h : IsPainleveIOn w U)
    (hU : IsOpen U) (hc : IsConnected U) :
    ∃ W : ℂ → ℂ, MeromorphicOn W univ ∧ EqOn W w U := by
  sorry

/-- DLMF §32.2(i): the Painlevé property of `PII`: every solution on a connected open set
extends to a function meromorphic in the whole plane. -/
@[dlmf 32.2.i]
theorem IsPainleveIIOn.exists_meromorphic {α : ℂ} {w : ℂ → ℂ} {U : Set ℂ}
    (h : IsPainleveIIOn α w U) (hU : IsOpen U) (hc : IsConnected U) :
    ∃ W : ℂ → ℂ, MeromorphicOn W univ ∧ EqOn W w U := by
  sorry

/-- DLMF §32.2(i): the Painlevé property of `PIV`: every solution on a connected open set
extends to a function meromorphic in the whole plane. -/
@[dlmf 32.2.i]
theorem IsPainleveIVOn.exists_meromorphic {α β : ℂ} {w : ℂ → ℂ} {U : Set ℂ}
    (h : IsPainleveIVOn α β w U) (hU : IsOpen U) (hc : IsConnected U) :
    ∃ W : ℂ → ℂ, MeromorphicOn W univ ∧ EqOn W w U := by
  sorry

/-- DLMF §32.2(i): the Painlevé property of `PIII` (fixed singularity at `0`): for a solution
on a connected open set `U`, the function `t ↦ w(eᵗ)` extends to a function meromorphic in
the whole `t`-plane. -/
@[dlmf 32.2.i]
theorem IsPainleveIIIOn.exists_meromorphic_exp {α β γ δ : ℂ} {w : ℂ → ℂ} {U : Set ℂ}
    (h : IsPainleveIIIOn α β γ δ w U) (hU : IsOpen U) {T : Set ℂ} (hT : IsOpen T)
    (hTc : IsConnected T) (hTU : ∀ t ∈ T, Complex.exp t ∈ U) :
    ∃ W : ℂ → ℂ, MeromorphicOn W univ ∧ ∀ t ∈ T, W t = w (Complex.exp t) := by
  sorry

/-- DLMF §32.2(i): the Painlevé property of `PV` (fixed singularity at `0`): `t ↦ w(eᵗ)`
extends to a function meromorphic in the whole `t`-plane. -/
@[dlmf 32.2.i]
theorem IsPainleveVOn.exists_meromorphic_exp {α β γ δ : ℂ} {w : ℂ → ℂ} {U : Set ℂ}
    (h : IsPainleveVOn α β γ δ w U) (hU : IsOpen U) {T : Set ℂ} (hT : IsOpen T)
    (hTc : IsConnected T) (hTU : ∀ t ∈ T, Complex.exp t ∈ U) :
    ∃ W : ℂ → ℂ, MeromorphicOn W univ ∧ ∀ t ∈ T, W t = w (Complex.exp t) := by
  sorry

end DLMF.Painleve
