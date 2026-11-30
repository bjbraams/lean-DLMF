/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Framework
public import DLMFMathlib.Analysis.Asymptotics.WatsonSector
public import DLMF.IncompleteGamma.Basic.Definitions
public import Mathlib.RingTheory.Binomial
public import DLMF.Airy.Basic.Definitions
import DLMF.Airy.StieltjesForm
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMF.Airy.Relations.InverseBesselRelations
import DLMF.Airy.Relations.BesselRepresentations
import DLMF.Confluent.TricomiRotated
import DLMFMathlib.Analysis.Asymptotics.WatsonRotated
import DLMF.Confluent.IntegralRepresentations.EulerAndBessel
import DLMFMathlib.Analysis.SpecialFunctions.Complex.ArgLog
import DLMF.Airy.Basic.Properties
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Airy expansion coefficients and rotated Laplace integrals

The coefficient and remainder data of the Airy asymptotic expansions of DLMF §9.7, and the
Laplace integrals of the Airy kernel `t^{a-1}(1+t)^β` along rotated rays with Watson's lemma.

## Main definitions

* `airyU`, `airyV`: the expansion coefficients `u_k`, `v_k` (DLMF 9.7.2).
* `airyChi`: the Gamma-ratio error multiplier `χ` (DLMF 9.7.3).
* `AiryKind`, `airyFunction`, `airyPrefactor`, `airyExponentialSum`, `airyRemainder`: the four
  Airy functions, their exponential prefactors, truncated expansions and exact remainders.
* `airyOscillatoryApproximation`, `airyOscillatoryError`: truncated oscillatory expansions on
  the negative axis and their error envelope.
* `airyRotatedBiApprox`: the expansions of `Bi` on the rays `arg z = ±π/3`.
* `airyErrorMultiplier`: the piecewise error multiplier of DLMF 9.7.17.
* `airyTerminator`, `airyOptimalIndex`, `airyHyperasymptoticRemainder`: terminants, the
  near-optimal truncation index and the second-level remainder of DLMF 9.7.20–9.7.23.
* `RotatedExpansions.laplace`: the Laplace integral of the Airy kernel along a rotated ray.

## Main results

* `airyU_product`, `airyU_recurrence`: product form and recurrence of `u_k` (DLMF 9.7.2).
* `airyChi_isEquivalent`: `χ(x) ∼ √(πx/2)` (DLMF 9.7.4).
* `RotatedExpansions.hasAsymptoticExpansion`: Watson's lemma for the rotated Airy kernel.

## Implementation notes

On the rays `|arg z| = 2π/3` the phase of `ζ` in `airyErrorMultiplier` is inherited from `z`.
The terminant `airyTerminator` takes an explicit logarithmic argument to retain the Gamma
branch.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF.Confluent

open scoped Real Topology Interval

namespace DLMF.Airy

/-- Airy expansion coefficient u_k, including u_0=1. -/
@[expose]
def airyU (k : ℕ) : ℝ :=
  (ascPochhammer ℝ k).eval (1 / 6) * (ascPochhammer ℝ k).eval (5 / 6) /
    (2 ^ k * k.factorial)
/-- Airy derivative expansion coefficient v_k, including v_0=1. -/
@[expose]
def airyV (k : ℕ) : ℝ := (6 * (k : ℝ) + 1) / (1 - 6 * (k : ℝ)) * airyU k

/-- The defining equation of `airyV`. -/
theorem airyV_def (k : ℕ) : airyV k = (6 * (k : ℝ) + 1) / (1 - 6 * (k : ℝ)) * airyU k := rfl

/-- The Gamma-ratio error multiplier χ. -/
@[expose,
  dlmf 9.7.E3]
def airyChi (x : ℝ) : ℝ := Real.sqrt π * Real.Gamma (x / 2 + 1) / Real.Gamma (x / 2 + 1 / 2)

/-- The defining equation of `airyChi`. -/
theorem airyChi_def (x : ℝ) :
    airyChi x = Real.sqrt π * Real.Gamma (x / 2 + 1) / Real.Gamma (x / 2 + 1 / 2) := rfl

/-- Which of the four Airy functions is expanded. -/
inductive AiryKind where
  /-- `Ai`. -/
  | ai
  /-- `Ai'`. -/
  | aiDeriv
  /-- `Bi`. -/
  | bi
  /-- `Bi'`. -/
  | biDeriv
  deriving DecidableEq
/-- The function selected by an Airy expansion index. -/
@[expose]
def airyFunction : AiryKind → ℂ → ℂ
  | .ai => airyAi | .aiDeriv => airyAiDeriv | .bi => airyBi | .biDeriv => airyBiDeriv
/-- The exponential prefactor in DLMF 9.7.5–9.7.8. -/
@[expose]
def airyPrefactor (kind : AiryKind) (z : ℂ) : ℂ :=
  match kind with
  | .ai => exp (-airyZetaComplex z) / (2 * Real.sqrt π * z ^ (1 / 4 : ℂ))
  | .aiDeriv => -z ^ (1 / 4 : ℂ) * exp (-airyZetaComplex z) / (2 * Real.sqrt π)
  | .bi => exp (airyZetaComplex z) / (Real.sqrt π * z ^ (1 / 4 : ℂ))
  | .biDeriv => z ^ (1 / 4 : ℂ) * exp (airyZetaComplex z) / Real.sqrt π
/-- Signed coefficients in the exponential Airy expansions. -/
@[expose]
def airyExpansionCoeff (kind : AiryKind) (k : ℕ) : ℂ :=
  match kind with
  | .ai => (-1 : ℂ) ^ k * airyU k
  | .aiDeriv => (-1 : ℂ) ^ k * airyV k
  | .bi => airyU k
  | .biDeriv => airyV k
/-- A finite, normalized exponential Airy expansion. -/
@[expose]
def airyExponentialSum (kind : AiryKind) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range N, airyExpansionCoeff kind k / airyZetaComplex z ^ k
/-- The exact normalized remainder, not an arbitrarily chosen error function. -/
@[expose]
def airyRemainder (kind : AiryKind) (N : ℕ) (z : ℂ) : ℂ :=
  airyFunction kind z / airyPrefactor kind z - airyExponentialSum kind N z
/-- Even or odd subseries in an oscillatory expansion. -/
@[expose]
def airyOscillatorySum (derivative : Bool) (parity N : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range N, (-1 : ℂ) ^ k *
    (if derivative then airyV (2 * k + parity) else airyU (2 * k + parity)) /
      airyZetaComplex z ^ (2 * k + parity)
/-- The algebraic prefactor of a negative-axis expansion. -/
@[expose]
def airyOscillatoryPrefactor (kind : AiryKind) (z : ℂ) : ℂ :=
  match kind with
  | .ai | .bi => 1 / (Real.sqrt π * z ^ (1 / 4 : ℂ))
  | .aiDeriv | .biDeriv => z ^ (1 / 4 : ℂ) / Real.sqrt π
/-- The two separately truncated oscillatory series, with the stated sine/cosine signs. -/
@[expose]
def airyOscillatoryApproximation (kind : AiryKind) (N M : ℕ) (z : ℂ) : ℂ :=
  let θ := airyZetaComplex z - π / 4
  airyOscillatoryPrefactor kind z * match kind with
    | .ai => cos θ * airyOscillatorySum false 0 N z + sin θ * airyOscillatorySum false 1 M z
    | .aiDeriv => sin θ * airyOscillatorySum true 0 N z - cos θ * airyOscillatorySum true 1 M z
    | .bi => -sin θ * airyOscillatorySum false 0 N z + cos θ * airyOscillatorySum false 1 M z
    | .biDeriv => cos θ * airyOscillatorySum true 0 N z + sin θ * airyOscillatorySum true 1 M z
/-- A positive error envelope; it does not divide by an oscillatory leading term. -/
@[expose]
def airyOscillatoryError (kind : AiryKind) (N M : ℕ) (z : ℂ) : ℝ :=
  ‖airyOscillatoryPrefactor kind z‖ * Real.exp |(airyZetaComplex z).im| *
    (‖airyZetaComplex z‖ ^ (-(2 * N : ℤ)) + ‖airyZetaComplex z‖ ^ (-(2 * M + 1 : ℤ)))
/-- Rotated Bi approximations on their two Stokes rays. -/
@[expose]
def airyRotatedBiApprox (derivative : Bool) (ε : ℝ) (N M : ℕ) (z : ℂ) : ℂ :=
  let θ := airyZetaComplex z - π / 4 - ε * I * Real.log 2 / 2
  if derivative then
    (2 / π : ℂ) ^ (1 / 2 : ℂ) * exp (-ε * (π * I / 6)) * z ^ (1 / 4 : ℂ) *
      (-sin θ * airyOscillatorySum true 0 N z + cos θ * airyOscillatorySum true 1 M z)
  else
    (2 / π : ℂ) ^ (1 / 2 : ℂ) * exp (ε * (π * I / 6)) * z ^ (-1 / 4 : ℂ) *
      (cos θ * airyOscillatorySum false 0 N z + sin θ * airyOscillatorySum false 1 M z)
/-- The piecewise complex error multiplier in 9.7.17; the phase of ζ is inherited from z.
On the ray `|arg z| = 2π/3` we have `sin(ph ζ) = 0`, and DLMF's `min(|csc(ph ζ)|, χ + 1)` is
`χ + 1`; the case is written out because Lean's `0⁻¹ = 0` would give `0`.
The last case is used only for `2π/3 < |arg z| < π`: the 9.7.17 statements assume
`z ∈ slitPlane`, which excludes `|arg z| = π`, where `cos(ph ζ) = 0` and DLMF gives no bound. -/
@[expose,
  dlmf 9.7.E17]
def airyErrorMultiplier (n : ℕ) (σ : ℝ) (z : ℂ) : ℝ :=
  if |arg z| ≤ π / 3 then 1 else
  if |arg z| ≤ 2 * π / 3 then
    (if Real.sin (3 * arg z / 2) = 0 then airyChi (n + σ) + 1
      else min |(Real.sin (3 * arg z / 2))⁻¹| (airyChi (n + σ) + 1)) else
    Real.sqrt (2 * π * (n + σ)) / |Real.cos (3 * arg z / 2)| ^ ((n : ℝ) + σ) + airyChi (n + σ) + 1
/-- The terminant, with an explicit logarithmic argument to retain the Gamma branch. -/
@[expose,
  dlmf 9.7.E22]
def airyTerminator (p w : ℂ) : ℂ := exp (exp w) / (2 * π) * Gamma p *
    upperIncompleteGammaOnLog (1 - p) w

/-- The defining equation of `airyTerminator`. -/
theorem airyTerminator_def (p w : ℂ) :
    airyTerminator p w = exp (exp w) / (2 * π) * Gamma p * upperIncompleteGammaOnLog (1 - p) w :=
  rfl

/-- The near-optimal exponential truncation index. -/
@[expose]
def airyOptimalIndex (z : ℂ) : ℕ := ⌊2 * ‖airyZetaComplex z‖⌋₊

/-- The defining equation of `airyOptimalIndex`. -/
theorem airyOptimalIndex_def (z : ℂ) : airyOptimalIndex z = ⌊2 * ‖airyZetaComplex z‖⌋₊ := rfl

/-- Exact second-level remainder after re-expanding the normalized Ai remainder. -/
@[expose]
def airyHyperasymptoticRemainder (derivative : Bool) (m n : ℕ) (z : ℂ) : ℂ :=
  airyRemainder (if derivative then .aiDeriv else .ai) n z -
    (-1 : ℂ) ^ (if derivative then n - 1 else n) *
      ∑ k ∈ Finset.range m, (-1 : ℂ) ^ k * (if derivative then airyV k else airyU k) *
        airyTerminator ((n : ℂ) - k) (log 2 + airyLogZeta z) / airyZetaComplex z ^ k

/-- The recurrence for `u_k`, cleared of denominators and cast to `ℂ`. -/
theorem airyU_succ_mul (k : ℕ) :
    (airyU (k + 1) : ℂ) * ((2 * k + 1) * 216 * (k + 1)) =
      (6 * k + 1) * (6 * k + 3) * (6 * k + 5) * airyU k := by
  have h' : airyU (k + 1) * ((2 * k + 1) * 216 * (k + 1)) =
      (6 * k + 1) * (6 * k + 3) * (6 * k + 5) * airyU k := by
    simp only [airyU, ascPochhammer_succ_eval, pow_succ, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hp : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  exact_mod_cast h'

/-- `u_k · 216^k k! · ∏_{j<k}(2j+1) = ∏_{j<3k}(2j+1)`. -/
theorem airyU_mul_oddProd (k : ℕ) :
    (airyU k : ℂ) * ((216 : ℂ) ^ k * k.factorial) * ∏ j ∈ Finset.range k, (2 * (j : ℂ) + 1) =
      ∏ j ∈ Finset.range (3 * k), (2 * (j : ℂ) + 1) := by
  induction k with
  | zero => simp [airyU]
  | succ k ih =>
    rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by ring, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, ← ih,
      Nat.factorial_succ]
    push_cast
    linear_combination (216 ^ k * (k.factorial : ℂ) * ∏ j ∈ Finset.range k, (2 * (j : ℂ) + 1)) *
      airyU_succ_mul k

/-- The product form `u_k = ∏_{j<2k} (2k + 1 + 2j) / (216^k k!)` of the Airy coefficients
(DLMF 9.7.2). -/
@[dlmf 9.7.E2]
theorem airyU_product (k : ℕ) :
    (airyU k : ℂ) = (∏ j ∈ Finset.range (2 * k), (2 * (k : ℂ) + 1 + 2 * j)) /
      ((216 : ℂ) ^ k * k.factorial) := by
  have h := airyU_mul_oddProd k
  rw [show 3 * k = k + 2 * k by ring, Finset.prod_range_add] at h
  have hQ : ∏ j ∈ Finset.range k, (2 * (j : ℂ) + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by norm_cast
  have hD : (216 : ℂ) ^ k * k.factorial ≠ 0 := by
    have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) this
  rw [eq_div_iff hD]
  apply mul_right_cancel₀ hQ
  rw [h, mul_comm (∏ j ∈ Finset.range k, _)]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  push_cast; ring

/-- The recurrence `u_{k+1} = (6k+1)(6k+3)(6k+5) / ((2k+1) 216 (k+1)) · u_k` (DLMF 9.7.2). -/
@[dlmf 9.7.E2]
theorem airyU_recurrence (k : ℕ) :
    airyU (k + 1) = ((6 * (k : ℝ) + 1) * (6 * k + 3) * (6 * k + 5)) /
      ((2 * k + 1) * 216 * (k + 1)) * airyU k := by
  simp only [airyU, ascPochhammer_succ_eval, pow_succ, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hp : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2k : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- `χ(x) ∼ √(πx/2)` as `x → ∞` (DLMF 9.7.4). -/
@[dlmf 9.7.E4]
theorem airyChi_isEquivalent  :
    (fun x : ℝ => airyChi x) ~[atTop] (fun x => Real.sqrt (π * x / 2)) := by
  have h := (DLMF.Gamma.Gamma_ratio_power (a := 1) (b := 1 / 2)).comp
    (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have h' := (Complex.continuous_re.tendsto _).comp h
  simp only [Complex.one_re] at h'
  refine isEquivalent_of_tendsto_one ?_
  apply h'.congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hx2 : (0 : ℝ) ≤ x / 2 := by positivity
  simp only [Function.comp_apply, id]
  have e1 : ((x / 2 : ℝ) : ℂ) + 1 = ((x / 2 + 1 : ℝ) : ℂ) := by push_cast; ring
  have e2 : ((x / 2 : ℝ) : ℂ) + 1 / 2 = ((x / 2 + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
  have e3 : ((x / 2 : ℝ) : ℂ) ^ ((1 : ℂ) - 1 / 2) = ((Real.sqrt (x / 2) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx2]; norm_num
  rw [e1, e2, e3, Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_div,
    ← Complex.ofReal_div, Complex.ofReal_re]
  simp only [Pi.div_apply]
  rw [airyChi,
    show π * x / 2 = π * (x / 2) by ring, Real.sqrt_mul Real.pi_pos.le]
  have hs : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp

/-! ### Rotated Laplace integrals and the exponential expansions (DLMF 9.7.5–9.7.14)

The principal-branch Kummer `U` representation gives the expansion of `Ai` only for
`|arg z| < 2π/3`. To reach the full sector `|arg z| ≤ π - δ` we use the Laplace integrals of
`t^{a-1}(1+t)^β` along rotated rays `arg t = θ`, `θ ∈ (-π, π)`, identify them with `Ai` by the
identity theorem, and glue finitely many sectors. The expansions of `Bi`, `Bi'` and the
oscillatory and Stokes-ray expansions then follow from the connection formulas.
-/

/-- The kernel `t^{a-1} (1+t)^β` of the rotated Laplace integrals for the Airy functions. -/
@[expose]
def RotatedExpansions.kernel (a β : ℝ) (t : ℂ) : ℂ := t ^ ((a : ℂ) - 1) * (1 + t) ^ (β : ℂ)

/-- The defining equation of `kernel`. -/
theorem RotatedExpansions.kernel_def (a β : ℝ) (t : ℂ) :
    RotatedExpansions.kernel a β t = t ^ ((a : ℂ) - 1) * (1 + t) ^ (β : ℂ) := rfl

/-- The Laplace transform of the kernel along the ray `arg t = θ`, in the rotated variable. -/
@[expose]
def RotatedExpansions.laplace (a β θ : ℝ) (W : ℂ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), Complex.exp (-(W * r)) • RotatedExpansions.kernel a β (r * exp (θ * I))

/-- `r e^{iu} ≠ 0` for `r > 0`. -/
theorem RotatedExpansions.ofReal_mul_exp_ne_zero {r : ℝ} (hr : 0 < r) (u : ℝ) :
    (r : ℂ) * exp (u * I) ≠ 0 :=
  mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (exp_ne_zero _)

/-- `arg (r e^{iu}) = u` for `r > 0`, `u ∈ (-π, π]`. -/
theorem RotatedExpansions.arg_ofReal_mul_exp {r : ℝ} (hr : 0 < r) {u : ℝ}
    (h1 : -π < u) (h2 : u ≤ π) :
    arg ((r : ℂ) * exp (u * I)) = u := by
  rw [exp_mul_I]
  exact arg_mul_cos_add_sin_mul_I hr ⟨h1, h2⟩

/-- `r e^{iu}` lies in the slit plane for `r > 0`, `|u| < π`. -/
theorem RotatedExpansions.mem_slitPlane {r : ℝ} (hr : 0 < r) {u : ℝ} (hu : |u| < π) :
    (r : ℂ) * exp (u * I) ∈ slitPlane := by
  rw [mem_slitPlane_iff_arg]
  refine ⟨?_, RotatedExpansions.ofReal_mul_exp_ne_zero hr u⟩
  rw [RotatedExpansions.arg_ofReal_mul_exp hr (by linarith [neg_abs_le u])
      (by linarith [le_abs_self u])]
  exact (by linarith [le_abs_self u] : u < π).ne

/-- The kernel is holomorphic at `r e^{iu}`, `r > 0`, `|u| < π`. -/
theorem RotatedExpansions.differentiableAt_kernel (a β : ℝ) {r : ℝ} (hr : 0 < r) {u : ℝ}
    (hu : |u| < π) :
    DifferentiableAt ℂ (RotatedExpansions.kernel a β) ((r : ℂ) * exp (u * I)) := by
  unfold RotatedExpansions.kernel
  exact (differentiableAt_id.cpow (differentiableAt_const _)
      (RotatedExpansions.mem_slitPlane hr hu)).mul
    ((differentiableAt_const _ |>.add differentiableAt_id).cpow (differentiableAt_const _)
      (StieltjesBounds.one_add_mem hr.le hu))

/-- The kernel along a ray is continuous on `(0, ∞)`. -/
theorem RotatedExpansions.continuousOn_kernel (a β : ℝ) {θ : ℝ} (hθ : |θ| < π) :
    ContinuousOn (fun r : ℝ => RotatedExpansions.kernel a β ((r : ℂ) * exp (θ * I))) (Ioi 0) :=
  fun r hr => (ContinuousAt.comp (g := RotatedExpansions.kernel a β)
      (f := fun r : ℝ => (r : ℂ) * exp (θ * I))
    (RotatedExpansions.differentiableAt_kernel a β hr hθ).continuousAt
    (by fun_prop : Continuous fun r : ℝ => (r : ℂ) * exp (θ * I)).continuousAt).continuousWithinAt

/-- Uniform bound for the kernel on a closed sector `|u| ≤ Φ < π`. -/
theorem RotatedExpansions.kernel_bound (a β : ℝ) {Φ : ℝ} (hΦ : Φ < π) :
    ∃ C > 0, ∀ r : ℝ, 0 < r → ∀ u : ℝ, |u| ≤ Φ →
      ‖RotatedExpansions.kernel a β (r * exp (u * I))‖ ≤ C * (r ^ (a - 1) * (1 + r) ^ |β|) := by
  obtain ⟨c, hc, hcle⟩ := Complex.exists_pos_le_norm_one_add_ofReal_mul_exp hΦ
  have hc' : 0 < min c 1 := lt_min hc one_pos
  refine ⟨(min c 1) ^ (-|β|), by positivity, fun r hr u hu => ?_⟩
  have hc'1 : min c 1 ≤ 1 := min_le_right _ _
  have h1 : min c 1 ≤ ‖1 + (r : ℂ) * exp (u * I)‖ := (min_le_left _ _).trans (hcle r hr.le u hu)
  have h2 : ‖1 + (r : ℂ) * exp (u * I)‖ ≤ 1 + r := by
    refine (norm_add_le _ _).trans ?_; rw [norm_one, Complex.norm_ofReal_mul_exp_ofReal_mul_I hr.le]
  rw [RotatedExpansions.kernel, norm_mul, show ((a : ℂ) - 1) = ((a - 1 : ℝ) : ℂ) by push_cast; ring,
    norm_cpow_real, norm_cpow_real, Complex.norm_ofReal_mul_exp_ofReal_mul_I hr.le]
  have hr1 : 1 ≤ 1 + r := by linarith
  have hb : ‖1 + (r : ℂ) * exp (u * I)‖ ^ β ≤ (min c 1) ^ (-|β|) * (1 + r) ^ |β| := by
    rcases le_total 0 β with hβ | hβ
    · rw [abs_of_nonneg hβ]
      calc ‖1 + (r : ℂ) * exp (u * I)‖ ^ β ≤ (1 + r) ^ β :=
            Real.rpow_le_rpow (norm_nonneg _) h2 hβ
        _ ≤ (min c 1) ^ (-β) * (1 + r) ^ β := by
            refine le_mul_of_one_le_left (by positivity) ?_
            exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hc' hc'1 (by linarith)
    · rw [abs_of_nonpos hβ, neg_neg]
      calc ‖1 + (r : ℂ) * exp (u * I)‖ ^ β ≤ (min c 1) ^ β :=
            Real.rpow_le_rpow_of_nonpos hc' h1 hβ
        _ ≤ (min c 1) ^ β * (1 + r) ^ (-β) := by
            refine le_mul_of_one_le_right (by positivity) ?_
            exact Real.one_le_rpow hr1 (by linarith)
  have hra := Real.rpow_nonneg hr.le (a - 1)
  calc r ^ (a - 1) * ‖1 + (r : ℂ) * exp (u * I)‖ ^ β
      ≤ r ^ (a - 1) * ((min c 1) ^ (-|β|) * (1 + r) ^ |β|) := by gcongr
    _ = _ := by ring

/-- The damped kernel along a ray is integrable on `(0, ∞)`. -/
theorem RotatedExpansions.integrableOn (a β : ℝ) (ha : 0 < a) {θ : ℝ} (hθ : |θ| < π)
    {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun r : ℝ => Real.exp (-c * r) •
        RotatedExpansions.kernel a β ((r : ℂ) * exp (θ * I)))
      (Ioi 0) := by
  obtain ⟨C, hC, hb⟩ := RotatedExpansions.kernel_bound a β (Φ := |θ|) hθ
  obtain ⟨N, hN⟩ : ∃ N : ℕ, |β| ≤ N := ⟨⌈|β|⌉₊, Nat.le_ceil _⟩
  refine Integrable.mono' ((integrableOn_exp_mul_rpow_mul_one_add_pow (s := a - 1) (by linarith)
    hc N).const_mul C) ?_ ?_
  · exact (((by fun_prop : Continuous fun r : ℝ => Real.exp (-c * r)).continuousOn).smul
      (RotatedExpansions.continuousOn_kernel a β hθ)).aestronglyMeasurable measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr => ?_)
    have hr : (0 : ℝ) < r := hr
    rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
    have h1 := hb r hr θ le_rfl
    have h2 : (1 + r) ^ |β| ≤ (1 + r) ^ (N : ℕ) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) hN
    have hra := Real.rpow_nonneg hr.le (a - 1)
    calc Real.exp (-c * r) * ‖RotatedExpansions.kernel a β ((r : ℂ) * exp (θ * I))‖
        ≤ Real.exp (-c * r) * (C * (r ^ (a - 1) * (1 + r) ^ |β|)) := by gcongr
      _ ≤ Real.exp (-c * r) * (C * (r ^ (a - 1) * (1 + r) ^ N)) := by gcongr
      _ = C * (Real.exp (-c * r) * r ^ (a - 1) * (1 + r) ^ N) := by ring

/-- The rotated Laplace transform is holomorphic on the right half-plane. -/
theorem RotatedExpansions.differentiableOn_laplace (a β : ℝ) (ha : 0 < a) {θ : ℝ} (hθ : |θ| < π) :
    DifferentiableOn ℂ (RotatedExpansions.laplace a β θ) {W : ℂ | 0 < W.re} := by
  intro W hW
  have hW : 0 < W.re := hW
  have h := differentiableOn_integral_cexp_neg_mul_smul
    (RotatedExpansions.integrableOn a β ha hθ (half_pos hW))
  exact (h.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds
    (show W.re / 2 < W.re by linarith))).differentiableWithinAt

/-- Rotation of the ray of integration from `0` to `θ`, `|θ| < π`. -/
theorem RotatedExpansions.laplace_rotate (a β : ℝ) (ha : 0 < a) {θ : ℝ} (hθ : |θ| < π) {w : ℂ}
    (hw : ∀ y ∈ [[0, θ]], 0 < (w * exp (y * I)).re) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-(w * t)) * RotatedExpansions.kernel a β t =
      exp (θ * I) * RotatedExpansions.laplace a β θ (w * exp (θ * I)) := by
  obtain ⟨C, hC, hb⟩ := RotatedExpansions.kernel_bound a β (Φ := |θ|) hθ
  have hy : ∀ y ∈ [[0, θ]], |y| ≤ |θ| := fun y hy => abs_le_abs_of_mem_uIcc_zero hy
  have h := integral_cexp_neg_mul_mul_eq_rotate (F := RotatedExpansions.kernel a β)
      (θ := θ) (σ := a)
    (C := C * 2 ^ |β|) (k := a - 1 + |β|) (z := w) ha ?_ ?_ ?_ hw
  · rw [h, RotatedExpansions.laplace]
    rfl
  · intro r hr y hy'
    exact RotatedExpansions.differentiableAt_kernel a β hr ((hy y hy').trans_lt hθ)
  · intro r hr hr1 y hy'
    refine (hb r hr y (hy y hy')).trans ?_
    have : (1 + r) ^ |β| ≤ 2 ^ |β| :=
      Real.rpow_le_rpow (by linarith) (by linarith) (abs_nonneg _)
    have hra := Real.rpow_nonneg hr.le (a - 1)
    calc C * (r ^ (a - 1) * (1 + r) ^ |β|) ≤ C * (r ^ (a - 1) * 2 ^ |β|) := by gcongr
      _ = C * 2 ^ |β| * r ^ (a - 1) := by ring
  · intro r hr y hy'
    have hr0 : 0 < r := by linarith
    refine (hb r hr0 y (hy y hy')).trans ?_
    have h2 : (1 + r) ^ |β| ≤ (2 * r) ^ |β| :=
      Real.rpow_le_rpow (by linarith) (by linarith) (abs_nonneg _)
    rw [Real.mul_rpow (by norm_num) hr0.le] at h2
    have hra := Real.rpow_nonneg hr0.le (a - 1)
    calc C * (r ^ (a - 1) * (1 + r) ^ |β|) ≤ C * (r ^ (a - 1) * (2 ^ |β| * r ^ |β|)) := by
          gcongr
      _ = C * 2 ^ |β| * r ^ (a - 1 + |β|) := by rw [Real.rpow_add hr0]; ring

/-- **Watson's lemma** for the rotated Airy kernel, in the rotated variable. -/
theorem RotatedExpansions.hasAsymptoticExpansion (a β : ℝ) (ha : 0 < a) {θ : ℝ}
    (hθ : |θ| < π) {δ : ℝ}
    (hδ : 0 < δ) :
    HasAsymptoticExpansion (sectorAtTop δ) (fun (n : ℕ) (W : ℂ) => W ^ (-((n : ℂ) + a)))
      (fun n => Complex.Gamma ((n : ℂ) + a) • exp (θ * I * ((n : ℂ) + a)) •
        Ring.choose (β : ℂ) n)
      (fun W => exp (θ * I) • RotatedExpansions.laplace a β θ W) := by
  have hθ1 : -π < θ := by linarith [neg_abs_le θ]
  have hθ2 : θ ≤ π := by linarith [le_abs_self θ]
  refine hasAsymptoticExpansion_integral_cexp_smul_rotate (c := 1) (μ := (a : ℂ)) hθ1 hθ2
    (by simpa using ha) hδ (RotatedExpansions.integrableOn a β ha hθ one_pos) fun N => ?_
  have hbin := one_add_mul_cpow_sub_sum_isBigO (exp (θ * I)) (β : ℂ) N
  have hpow : (fun r : ℝ => ((r : ℂ) * exp (θ * I)) ^ ((a : ℂ) - 1)) =O[𝓝[>] 0]
      fun r : ℝ => r ^ (a - 1) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr : (0 : ℝ) < r := hr
    rw [show ((a : ℂ) - 1) = ((a - 1 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real,
      Complex.norm_ofReal_mul_exp_ofReal_mul_I hr.le, one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
  refine (hpow.mul hbin).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hr : (0 : ℝ) < r := hr
    have ht := RotatedExpansions.ofReal_mul_exp_ne_zero hr θ
    simp only [RotatedExpansions.kernel, smul_eq_mul, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [show ((n : ℂ) + (a : ℂ) - 1) = ((a : ℂ) - 1) + n by ring, cpow_add _ _ ht, cpow_natCast]
    ring
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hr : (0 : ℝ) < r := hr
    simp only [ofReal_re]
    rw [show (N : ℝ) + a - 1 = (a - 1) + N by ring, Real.rpow_add hr, Real.rpow_natCast]

end DLMF.Airy
end
