/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Painleve.Airy
public import DLMF.ParabolicCylinder.Basic.Functions
public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import DLMF.Confluent.Basic.Whittaker
public import DLMF.Confluent.Basic.ErrorFunctions
public import DLMF.Painleve.Basic.Solutions
public import DLMF.Painleve.Basic.Equations
public import DLMF.Bessel.Basic.Definitions
import DLMF.Painleve.RationalDLMF
import DLMF.Painleve.RationalPII
import DLMF.Weierstrass.EllipticFunctionsAndInvariants
import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import DLMF.OrthogonalPolynomials.Differential.JacobiEquation
import DLMF.Confluent.Recurrence.Derivatives
import DLMF.Confluent.Recurrence.TricomiDerivatives
import DLMF.Confluent.Recurrence.Contiguous
import DLMF.ParabolicCylinder.Basic.Wronskians
import DLMF.ParabolicCylinder.Basic.WeberEquation
import DLMF.Hypergeometric.Basic.GaussEquation
import DLMF.ErrorFunctions.Basic.Properties
import DLMF.Confluent.Basic.KummerContiguous
import DLMF.Bessel.Basic.SecondKind
import DLMF.Bessel.Basic.WeberAndHankel
import DLMF.Bessel.Basic.Equation
import DLMF.Painleve.Basic.Transformations
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import DLMF.Painleve.SpecialSolutionsPII

/-!
# Special function solutions of the Painlevé equations (DLMF §32.10)

This file treats the special function solutions of `PV` and `PVI` in the DLMF normalization of
`DLMF.Painleve.Basic`. For each equation, the Riccati equation of §32.10 (the case `n = 0` of
the parameter conditions 32.10.23, 32.10.28) implies the Painlevé equation, and Whittaker and
hypergeometric functions solve the Riccati equations; Picard's solution of `PVI` is also
treated. The solutions of `PII`–`PIV` live in `DLMF.Painleve.SpecialSolutionsPII`.

## Main results

* `painleveV_of_riccati`, `painleveV_whittaker_riccati`: Riccati and Whittaker solutions of
  `PV` (DLMF 32.10.23, 32.10.25–32.10.27).
* `painleveVI_of_riccati`, `painleveVI_hypergeometric_riccati`: Riccati and hypergeometric
  solutions of `PVI` (DLMF 32.10.28–32.10.31).
* `painleveVI_picard`: Picard's solution of `PVI` (DLMF 32.10.32–32.10.34).

## Implementation notes

The hypergeometric solutions of the Riccati equation come from the linear ODE of `₂F₁`.


DLMF introduces the Riccati equation 32.10.29 of `PVI` with "If `n = 1`"; it is the case
`n = 0` of 32.10.28, i.e. `a + b + c + d = 1` (the Riccati equation implies `PVI` exactly
when `(1 - a - b - c)² = d² = 1 - 2δ`). The statement `painleveVI_of_riccati` uses
`δ = (1 - (1 - a - b - c)²)/2`.

The phrase "expressible in terms of special functions" (32.10.1 and the "iff" of 32.10.2,
32.10.11, 32.10.15–32.10.16, 32.10.23–32.10.24, 32.10.28) is not formalized; the existence
directions are covered for the Riccati cases.
-/

public noncomputable section

open Set Filter Complex Polynomial
open scoped Topology
open DLMF.Airy DLMF.Confluent DLMF.OrthogonalPolynomials

namespace DLMF.Painleve


/-! ## `PV` (§32.10(v)) -/

/-- DLMF 32.10.23, 32.10.25 (the case `n = 0` of 32.10.23): with `δ = -1/2`, if
`zw' = aw² + (b - a + ε₃z)w - b` (`ε₃ = ±1`) on an open set avoiding `z = 0` and the points
where `w ∈ {0, 1}`, then `w` solves `PV` with `α = a²/2`, `β = -b²/2` and `γ` given by
`a + b + ε₃γ = 1`. -/
@[dlmf 32.10.E23, dlmf 32.10.E25]
theorem painleveV_of_riccati {a b ε₃ : ℂ} (hε : ε₃ = 1 ∨ ε₃ = -1) {w : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (h0 : ∀ z ∈ U, z ≠ 0) (hw0 : ∀ z ∈ U, w z ≠ 0) (hw1 : ∀ z ∈ U, w z ≠ 1)
    (hw : ∀ z ∈ U, HasDerivAt w ((a * w z ^ 2 + (b - a + ε₃ * z) * w z - b) / z) z) :
    IsPainleveVOn (a ^ 2 / 2) (-b ^ 2 / 2) (ε₃ * (1 - a - b)) (-1 / 2) w U := by
  refine ⟨isODE2SolutionOn_of_hasDerivAt hU hw fun z hz => ?_, h0, hw0, hw1⟩
  have hz0 := h0 z hz
  have hw' := hw z hz
  have hw0' := hw0 z hz
  have hw1' := sub_ne_zero.mpr (hw1 z hz)
  refine (((((hw'.pow 2).const_mul a).add ((((hasDerivAt_id z).const_mul ε₃).const_add
    (b - a)).mul hw')).sub_const b).div (hasDerivAt_id z) hz0).congr_deriv ?_
  simp only [painleveVRhs, id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply]
  rcases hε with rfl | rfl <;> (field_simp; ring)

/-- DLMF 32.10.26–32.10.27: if `a ≠ 0`, then `w = -zφ'/(aφ)` with
`φ(z) = ζ^{-(a-b+1)/2}(C₁M_{κ,μ}(ζ) + C₂W_{κ,μ}(ζ)) e^{ζ/2}`, `ζ = ε₃z`, `κ = (a - b + 1)/2`,
`μ = (a + b)/2`, solves the Riccati equation 32.10.25 wherever `φ ≠ 0` (principal branches, `ζ`
in the slit plane, `1 + 2μ ∉ -ℕ`). -/
@[dlmf 32.10.E26, dlmf 32.10.E27]
theorem painleveV_whittaker_riccati {a b ε₃ C₁ C₂ : ℂ} (hε : ε₃ = 1 ∨ ε₃ = -1) (ha : a ≠ 0)
    (hμ : ∀ k : ℕ, 1 + (a + b) ≠ -k) :
    let φ := fun z : ℂ => (C₁ * whittakerM ((a - b + 1) / 2) ((a + b) / 2) (ε₃ * z) +
        C₂ * whittakerW ((a - b + 1) / 2) ((a + b) / 2) (ε₃ * z)) /
      (ε₃ * z) ^ ((a - b + 1) / 2) * exp (ε₃ * z / 2)
    ∀ z, ε₃ * z ∈ slitPlane → φ z ≠ 0 →
      HasDerivAt (fun z => -z * deriv φ z / (a * φ z))
        ((a * (-z * deriv φ z / (a * φ z)) ^ 2 +
          (b - a + ε₃ * z) * (-z * deriv φ z / (a * φ z)) - b) / z) z := by
  intro φ z hz hφ0
  have e1 : ε₃ ^ 2 = 1 := by rcases hε with h | h <;> simp [h]
  set B := 1 + (a + b) with hBdef
  have hB : ∀ k : ℕ, B ≠ -k := hμ
  have hB1 : ∀ k : ℕ, B + 1 ≠ -k := fun k hk => hB (k + 1) (by push_cast; linear_combination hk)
  have hB0 : B ≠ 0 := by simpa using hB 0
  have hB10 : B + 1 ≠ 0 := by simpa using hB1 0
  set K : ℂ → ℂ := fun ζ => C₁ * kummerM b B ζ + C₂ * kummerU b B ζ with hK
  set K1 : ℂ → ℂ := fun ζ => C₁ * (b / B * kummerM (b + 1) (B + 1) ζ) +
    C₂ * (-b * kummerU (b + 1) (B + 1) ζ) with hK1
  set K2 : ℂ → ℂ := fun ζ =>
    C₁ * (b / B * ((b + 1) / (B + 1) * kummerM (b + 1 + 1) (B + 1 + 1) ζ)) +
    C₂ * (-b * (-(b + 1) * kummerU (b + 1 + 1) (B + 1 + 1) ζ)) with hK2
  have hKd : ∀ ζ ∈ slitPlane, HasDerivAt K (K1 ζ) ζ := fun ζ hζ =>
    ((hasDerivAt_kummerM_shift hB ζ).const_mul C₁).add
      ((hasDerivAt_kummerU b B hζ).const_mul C₂)
  have hK1d : ∀ ζ ∈ slitPlane, HasDerivAt K1 (K2 ζ) ζ := fun ζ hζ =>
    ((((hasDerivAt_kummerM_shift hB1 ζ).const_mul (b / B))).const_mul C₁).add
      ((((hasDerivAt_kummerU (b + 1) (B + 1) hζ).const_mul (-b))).const_mul C₂)
  have hode : ∀ ζ ∈ slitPlane, ζ * K2 ζ + (B - ζ) * K1 ζ - b * K ζ = 0 := fun ζ hζ => by
    have hm := kummerM_ode_contiguous (a := b) (z := ζ) hB
    have hu := kummerU_ode_contiguous b B ζ (slitPlane_ne_zero hζ)
    have hM : ζ * (b / B * ((b + 1) / (B + 1) * kummerM (b + 2) (B + 2) ζ)) +
        (B - ζ) * (b / B * kummerM (b + 1) (B + 1) ζ) - b * kummerM b B ζ = 0 := by
      field_simp
      linear_combination b * hm
    simp only [hK, hK1, hK2]
    rw [show b + 1 + 1 = b + 2 by ring, show B + 1 + 1 = B + 2 by ring]
    linear_combination C₁ * hM + (C₂ * b) * hu
  have hrep : ∀ x, ε₃ * x ∈ slitPlane → φ x = (ε₃ * x) ^ b * K (ε₃ * x) := by
    intro x hx
    have h0 := slitPlane_ne_zero hx
    simp only [φ, hK, whittakerM, whittakerW]
    rw [show (a + b) / 2 - (a - b + 1) / 2 + 1 / 2 = b by ring,
      show 1 / 2 + (a + b) / 2 - (a - b + 1) / 2 = b by ring,
      show 1 + 2 * ((a + b) / 2) = B by rw [hBdef]; ring,
      show (a + b) / 2 + 1 / 2 = b + (a - b + 1) / 2 by ring,
      show 1 / 2 + (a + b) / 2 = b + (a - b + 1) / 2 by ring, cpow_add _ _ h0]
    have hk0 : (ε₃ * x) ^ ((a - b + 1) / 2) ≠ 0 := by
      rw [cpow_def_of_ne_zero h0]; exact exp_ne_zero _
    have hexp : exp (-(ε₃ * x / 2)) * exp (ε₃ * x / 2) = 1 := by
      rw [← exp_add]; ring_nf; simp
    generalize (ε₃ * x) ^ ((a - b + 1) / 2) = P at hk0 ⊢
    field_simp
    linear_combination ((ε₃ * x) ^ b * (C₁ * kummerM b B (ε₃ * x) +
      C₂ * kummerU b B (ε₃ * x))) * hexp
  have hlin : ∀ x : ℂ, HasDerivAt (fun x => ε₃ * x) ε₃ x := fun x => by
    simpa using (hasDerivAt_id x).const_mul ε₃
  set V := {x : ℂ | ε₃ * x ∈ slitPlane} with hV
  have hVo : IsOpen V := isOpen_slitPlane.preimage (continuous_const.mul continuous_id)
  have hzV : z ∈ V := hz
  set T : ℂ → ℂ := fun x => (ε₃ * x) ^ b with hT
  set ψ1 : ℂ → ℂ := fun x => b * T x / (ε₃ * x) * ε₃ * K (ε₃ * x) +
    T x * (K1 (ε₃ * x) * ε₃) with hψ1
  have hTd : ∀ x ∈ V, HasDerivAt T (b * T x / (ε₃ * x) * ε₃) x := fun x hx =>
    (hasDerivAt_cpow_of_mem_slitPlane (a := b) hx).comp x (hlin x)
  have hφd : ∀ x ∈ V, HasDerivAt φ (ψ1 x) x := fun x hx => by
    have h1 : HasDerivAt (fun x => T x * K (ε₃ * x)) (ψ1 x) x :=
      ((hTd x hx).mul ((hKd _ hx).comp x (hlin x))).congr_deriv
        (by simp only [hψ1, Function.comp_apply])
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hVo.mem_nhds hx] with y hy
    exact hrep y hy
  have hev : (fun x => -x * deriv φ x / (a * φ x)) =ᶠ[𝓝 z]
      fun x => -x * ψ1 x / (a * φ x) := by
    filter_upwards [hVo.mem_nhds hzV] with x hx
    rw [(hφd x hx).deriv]
  have hζ0 : ε₃ * z ≠ 0 := slitPlane_ne_zero hz
  have hψ1d : HasDerivAt ψ1 ((((b * (b * T z / (ε₃ * z) * ε₃)) * (ε₃ * z) - b * T z * ε₃) /
      (ε₃ * z) ^ 2 * ε₃) * K (ε₃ * z) + b * T z / (ε₃ * z) * ε₃ * (K1 (ε₃ * z) * ε₃) +
      ((b * T z / (ε₃ * z) * ε₃) * (K1 (ε₃ * z) * ε₃) + T z * (K2 (ε₃ * z) * ε₃ * ε₃))) z := by
    have := ((((hTd z hzV).const_mul b).div (hlin z) hζ0).mul_const ε₃).mul
      ((hKd _ hz).comp z (hlin z)) |>.add
      ((hTd z hzV).mul (((hK1d _ hz).comp z (hlin z)).mul_const ε₃))
    exact this.congr_deriv (by simp only [Function.comp_apply, Pi.div_apply])
  refine ((((hasDerivAt_id z).neg.mul hψ1d).div ((hφd z hzV).const_mul a)
    (mul_ne_zero ha hφ0)).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [(hφd z hzV).deriv, hrep z hz]
  rw [hrep z hz] at hφ0
  have hO := hode _ hz
  simp only [hψ1, hT, Pi.mul_apply, Pi.neg_apply, id_eq] at hφ0 ⊢
  have hs0 : (ε₃ * z) ^ b ≠ 0 := left_ne_zero_of_mul hφ0
  generalize (ε₃ * z) ^ b = t at hs0 hφ0 ⊢
  generalize K (ε₃ * z) = k at hφ0 hO ⊢
  generalize K1 (ε₃ * z) = k1 at hO ⊢
  generalize K2 (ε₃ * z) = k2 at hO ⊢
  have hk : k ≠ 0 := right_ne_zero_of_mul hφ0
  have hz0 : z ≠ 0 := right_ne_zero_of_mul hζ0
  have he0 : ε₃ ≠ 0 := left_ne_zero_of_mul hζ0
  field_simp
  rw [hBdef] at hO
  linear_combination (-ε₃ * k * z) * hO

/-! ## `PVI` (§32.10(vi)) -/

/-- DLMF 32.10.28–32.10.29 (the case `a + b + c + d = 1` of 32.10.28; DLMF writes "if `n = 1`",
which should read `n = 0`): if
`w' = aw²/(z(z-1)) + ((b + c)z - a - c)w/(z(z-1)) - b/(z-1)` on an open set avoiding
`z ∈ {0, 1}` and the points where `w ∈ {0, 1, z}`, then `w` solves `PVI` with `α = a²/2`,
`β = -b²/2`, `γ = c²/2` and `δ = (1 - d²)/2`, `d = 1 - a - b - c`. -/
@[dlmf 32.10.E28, dlmf 32.10.E29]
theorem painleveVI_of_riccati {a b c : ℂ} {w : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (h0 : ∀ z ∈ U, z ≠ 0) (h1 : ∀ z ∈ U, z ≠ 1) (hw0 : ∀ z ∈ U, w z ≠ 0)
    (hw1 : ∀ z ∈ U, w z ≠ 1) (hwz : ∀ z ∈ U, w z ≠ z)
    (hw : ∀ z ∈ U, HasDerivAt w (a * w z ^ 2 / (z * (z - 1)) +
      ((b + c) * z - a - c) / (z * (z - 1)) * w z - b / (z - 1)) z) :
    IsPainleveVIOn (a ^ 2 / 2) (-b ^ 2 / 2) (c ^ 2 / 2) ((1 - (1 - a - b - c) ^ 2) / 2) w U := by
  refine ⟨isODE2SolutionOn_of_hasDerivAt hU hw fun z hz => ?_, h0, h1, hw0, hw1, hwz⟩
  have hz0 := h0 z hz
  have hz1 := sub_ne_zero.mpr (h1 z hz)
  have hw' := hw z hz
  have hw0' := hw0 z hz
  have hw1' := sub_ne_zero.mpr (hw1 z hz)
  have hwz' := sub_ne_zero.mpr (hwz z hz)
  have hzz : z * (z - 1) ≠ 0 := mul_ne_zero hz0 hz1
  have hq : HasDerivAt (fun z : ℂ => z * (z - 1)) (2 * z - 1) z :=
    ((hasDerivAt_id z).mul ((hasDerivAt_id z).sub_const 1)).congr_deriv (by simp; ring)
  have hA := ((hw'.pow 2).const_mul a).div hq hzz
  have hB := (((((hasDerivAt_id z).const_mul (b + c)).sub_const a).sub_const c).div hq
    hzz).mul hw'
  have hC := (hasDerivAt_const z b).div ((hasDerivAt_id z).sub_const 1) hz1
  refine ((hA.add hB).sub hC).congr_deriv ?_
  simp only [painleveVIRhs, id_eq, Pi.pow_apply, Pi.div_apply,
    ]
  field_simp
  ring

/-- DLMF 32.10.30–32.10.31: if `a ≠ 0`, then `w(z) = (ζ - 1)φ'(ζ)/(aφ(ζ))`, `ζ = 1/(1 - z)`,
with `φ(ζ) = C₁F(b, -a; b + c; ζ) + C₂ζ^{1-b-c}F(1 - a - b - c, 1 - c; 2 - b - c; ζ)`, solves the
Riccati equation 32.10.29 wherever `φ(ζ) ≠ 0`. Here `F` is Gauss's series
`ordinaryHypergeometric`, so the statement is made for `|ζ| < 1` (with `ζ` in the slit plane
for the principal power and `b + c`, `2 - b - c` not nonpositive integers). -/
@[dlmf 32.10.E30, dlmf 32.10.E31]
theorem painleveVI_hypergeometric_riccati {a b c C₁ C₂ : ℂ} (ha : a ≠ 0)
    (hbc : ∀ k : ℕ, b + c ≠ -k) (hbc' : ∀ k : ℕ, 2 - b - c ≠ -k) :
    let φ := fun ζ : ℂ => C₁ * ordinaryHypergeometric b (-a) (b + c) ζ +
      C₂ * ζ ^ (1 - b - c) * ordinaryHypergeometric (1 - a - b - c) (1 - c) (2 - b - c) ζ
    let w := fun z : ℂ => (1 / (1 - z) - 1) * deriv φ (1 / (1 - z)) / (a * φ (1 / (1 - z)))
    ∀ z, z ≠ 1 → ‖1 / (1 - z)‖ < 1 → 1 / (1 - z) ∈ slitPlane → φ (1 / (1 - z)) ≠ 0 →
      HasDerivAt w (a * w z ^ 2 / (z * (z - 1)) + ((b + c) * z - a - c) / (z * (z - 1)) * w z -
        b / (z - 1)) z := by
  intro φ w z hz1 hzn hzs hφ0
  set F : ℂ → ℂ := ordinaryHypergeometric b (-a) (b + c) with hF
  set G : ℂ → ℂ := ordinaryHypergeometric (1 - a - b - c) (1 - c) (2 - b - c) with hG
  set Ω := {ζ : ℂ | ‖ζ‖ < 1} ∩ slitPlane with hΩ
  have hΩo : IsOpen Ω := (isOpen_lt continuous_norm continuous_const).inter isOpen_slitPlane
  have hne1 : ∀ ζ ∈ Ω, ζ ≠ 1 := fun ζ hζ h => by
    have h' : ‖ζ‖ < 1 := hζ.1
    simp [h] at h'
  have hFd : ∀ ζ ∈ Ω, DifferentiableAt ℂ F ζ := fun ζ hζ =>
    (DLMF.Hypergeometric.hasDerivAt_ordinaryHypergeometric hbc hζ.1).differentiableAt
  have hGd : ∀ ζ ∈ Ω, DifferentiableAt ℂ G ζ := fun ζ hζ =>
    (DLMF.Hypergeometric.hasDerivAt_ordinaryHypergeometric hbc' hζ.1).differentiableAt
  set ζ0 := 1 / (1 - z) with hζ0
  have hζΩ : ζ0 ∈ Ω := ⟨hzn, hzs⟩
  set φ1 : ℂ → ℂ := fun ζ => C₁ * deriv F ζ + C₂ * ((1 - b - c) * ζ ^ (1 - b - c) / ζ * G ζ +
    ζ ^ (1 - b - c) * deriv G ζ) with hφ1
  have hφd : ∀ ζ ∈ Ω, HasDerivAt φ (φ1 ζ) ζ := fun ζ hζ => by
    have := ((hFd ζ hζ).hasDerivAt.const_mul C₁).add
      (((hasDerivAt_cpow_of_mem_slitPlane (a := 1 - b - c) hζ.2).const_mul C₂).mul
          (hGd ζ hζ).hasDerivAt)
    exact this.congr_deriv (by simp only [hφ1]; ring)
  have hζ00 : ζ0 ≠ 0 := slitPlane_ne_zero hzs
  have hζ01 : ζ0 ≠ 1 := hne1 _ hζΩ
  have hoF := DLMF.Hypergeometric.ordinaryHypergeometric_ode (a := b) (b := -a) hbc hzn
  have hoG := DLMF.Hypergeometric.ordinaryHypergeometric_ode (a := 1 - a - b - c) (b := 1 - c)
    hbc' hzn
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at hoF hoG
  have hsd := hasDerivAt_cpow_of_mem_slitPlane (a := 1 - b - c) hzs
  have hA := ((hsd.const_mul (1 - b - c)).div (hasDerivAt_id ζ0) hζ00).mul (hGd ζ0 hζΩ).hasDerivAt
  have hB := hsd.mul (hasDerivAt_deriv_of_isOpen hΩo hGd hζΩ)
  have hφ1raw := ((hasDerivAt_deriv_of_isOpen hΩo hFd hζΩ).const_mul C₁).add
    ((hA.add hB).const_mul C₂)
  have hφ1d : HasDerivAt φ1 (-((b + c) - (b - a + 1) * ζ0) / (ζ0 * (1 - ζ0)) * φ1 ζ0 +
      (-a * b) / (ζ0 * (1 - ζ0)) * φ ζ0) ζ0 := by
    refine hφ1raw.congr_deriv ?_
    have hs0 : ζ0 ^ (1 - b - c) ≠ 0 := by
      rw [cpow_def_of_ne_zero hζ00]; exact exp_ne_zero _
    have h1 : (1 : ℂ) - ζ0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hζ01)
    simp only [hφ1, φ, id, Pi.div_apply]
    rw [← hF, ← hG]
    generalize ζ0 ^ (1 - b - c) = S at hs0 ⊢
    generalize deriv (deriv F) ζ0 = F2 at hoF ⊢
    generalize deriv (deriv G) ζ0 = G2 at hoG ⊢
    generalize deriv F ζ0 = F1 at hoF ⊢
    generalize deriv G ζ0 = G1 at hoG ⊢
    rw [← hF] at hoF; rw [← hG] at hoG
    generalize F ζ0 = F0 at hoF ⊢
    generalize G ζ0 = G0 at hoG ⊢
    field_simp
    linear_combination (C₁ * ζ0) * hoF + (C₂ * S * ζ0) * hoG
  have hL : HasDerivAt (fun ζ => φ1 ζ / φ ζ)
      (-((b + c) - (b - a + 1) * ζ0) / (ζ0 * (1 - ζ0)) * (φ1 ζ0 / φ ζ0) +
        (-a * b) / (ζ0 * (1 - ζ0)) - (φ1 ζ0 / φ ζ0) ^ 2) ζ0 :=
    (hφ1d.div (hφd ζ0 hζΩ) hφ0).congr_deriv (by field_simp)
  have h1z : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
  have hζd : HasDerivAt (fun z : ℂ => 1 / (1 - z)) (1 / (1 - z) ^ 2) z := by
    have := (hasDerivAt_const z (1 : ℂ)).div ((hasDerivAt_id z).const_sub 1) h1z
    exact this.congr_deriv (by simp)
  have hcont : ContinuousAt (fun z : ℂ => 1 / (1 - z)) z := hζd.continuousAt
  have hev : w =ᶠ[𝓝 z] fun z => (1 / (1 - z) - 1) * (φ1 (1 / (1 - z)) / φ (1 / (1 - z))) / a := by
    filter_upwards [hcont.preimage_mem_nhds (hΩo.mem_nhds hζΩ)] with x hx
    simp only [w]
    rw [(hφd _ hx).deriv]
    ring_nf
  have hwz : w z = (ζ0 - 1) * (φ1 ζ0 / φ ζ0) / a := by
    change (ζ0 - 1) * deriv φ ζ0 / (a * φ ζ0) = _
    rw [(hφd _ hζΩ).deriv]; ring_nf
  refine ((((hζd.sub_const 1).mul (hL.comp z hζd)).div_const a).congr_of_eventuallyEq
    hev).congr_deriv ?_
  rw [hwz]
  simp only [Function.comp_apply]
  rw [← hζ0]
  generalize φ1 ζ0 / φ ζ0 = L
  have hz0 : z ≠ 0 := by
    intro h; apply hζ01; rw [hζ0, h]; norm_num
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  rw [hζ0]
  have e : (1 : ℂ) / (1 - z) - 1 = z / (1 - z) := by field_simp; ring_nf
  have e2 : (1 : ℂ) - 1 / (1 - z) = -z / (1 - z) := by field_simp; ring_nf
  rw [e, e2]
  field_simp
  ring

/-- A holomorphic function that is real-valued near a point has zero derivative there. -/
private lemma deriv_eq_zero_of_im_eq_zero {r : ℂ → ℂ} {d z₀ : ℂ} (hr : HasDerivAt r d z₀)
    (him : ∀ᶠ z in 𝓝 z₀, (r z).im = 0) : d = 0 := by
  have key : ∀ c : ℂ, c ≠ 0 → (d * c).im = 0 := by
    intro c hc
    have h1 : HasDerivAt (fun t : ℝ => r (z₀ + (t : ℂ) * c)) (d * c) 0 := by
      have hl : HasDerivAt (fun t : ℝ => z₀ + (t : ℂ) * c) c 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const c
        simpa using this.const_add z₀
      have hr' : HasDerivAt r d (z₀ + ((0 : ℝ) : ℂ) * c) := by simpa using hr
      exact hr'.comp (0 : ℝ) hl
    have h2 : HasDerivAt (fun t : ℝ => (r (z₀ + (t : ℂ) * c)).im) (d * c).im 0 := by
      have := (Complex.imCLM.hasFDerivAt).comp_hasDerivAt (0 : ℝ) h1
      convert this using 1 <;> rfl
    have hcont : Tendsto (fun t : ℝ => z₀ + (t : ℂ) * c) (𝓝 0) (𝓝 z₀) := by
      have : Continuous (fun t : ℝ => z₀ + (t : ℂ) * c) := by fun_prop
      simpa using this.tendsto 0
    have hev : (fun t : ℝ => (r (z₀ + (t : ℂ) * c)).im) =ᶠ[𝓝 0] fun _ => (0 : ℝ) :=
      hcont.eventually him
    exact h2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)
  have h1 := key 1 one_ne_zero
  have h2 := key I I_ne_zero
  simp at h1 h2
  exact Complex.ext h2 h1

/-- If `ψ₁`, `ψ₂` are differentiable at `z₀` with `ψ₂(z₀) ≠ 0` and nonzero Wronskian there, then
`Im (ψ₁ ψ̄₂)` cannot vanish identically near `z₀`. -/
private lemma false_of_ratio_im_eq_zero {ψ₁ ψ₂ : ℂ → ℂ} {z₀ : ℂ} (h₁ : DifferentiableAt ℂ ψ₁ z₀)
    (h₂ : DifferentiableAt ℂ ψ₂ z₀) (hne : ψ₂ z₀ ≠ 0)
    (hW : ψ₁ z₀ * deriv ψ₂ z₀ - ψ₂ z₀ * deriv ψ₁ z₀ ≠ 0)
    (him : ∀ᶠ z in 𝓝 z₀, (ψ₁ z * (starRingEnd ℂ) (ψ₂ z)).im = 0) : False := by
  have hd : HasDerivAt (fun z => ψ₁ z / ψ₂ z)
      ((deriv ψ₁ z₀ * ψ₂ z₀ - ψ₁ z₀ * deriv ψ₂ z₀) / ψ₂ z₀ ^ 2) z₀ :=
    h₁.hasDerivAt.div h₂.hasDerivAt hne
  have hev : ∀ᶠ z in 𝓝 z₀, ψ₂ z ≠ 0 := h₂.continuousAt.eventually_ne hne
  have h0 := deriv_eq_zero_of_im_eq_zero hd (by
    filter_upwards [him, hev] with z hz hz2
    have hn : (Complex.normSq (ψ₂ z) : ℂ) ≠ 0 := by
      exact_mod_cast (Complex.normSq_pos.2 hz2).ne'
    have : ψ₁ z / ψ₂ z = ψ₁ z * (starRingEnd ℂ) (ψ₂ z) / (Complex.normSq (ψ₂ z) : ℂ) := by
      rw [Complex.normSq_eq_conj_mul_self]
      field_simp [hz2, (map_ne_zero (starRingEnd ℂ)).2 hz2]
    rw [this, Complex.div_ofReal_im, hz, zero_div])
  rw [div_eq_zero_iff] at h0
  rcases h0 with h0 | h0
  · exact hW (by linear_combination -h0)
  · exact hne (pow_eq_zero_iff two_ne_zero |>.1 h0)

/-- An entire function with two `ℝ`-independent periods is bounded. -/
private lemma isBounded_range_of_two_periods {f : ℂ → ℂ} {ω₁ ω₂ : ℂ} (hf : Continuous f)
    (hD : (ω₁ * (starRingEnd ℂ) ω₂).im ≠ 0)
    (h1 : Function.Periodic f ω₁) (h2 : Function.Periodic f ω₂) :
    Bornology.IsBounded (range f) := by
  set K : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) * ω₁ + (p.2 : ℂ) * ω₂) '' (Icc 0 1 ×ˢ Icc 0 1)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  refine (hK.image hf).isBounded.subset ?_
  rintro _ ⟨u, rfl⟩
  set D := (ω₁ * (starRingEnd ℂ) ω₂).im
  set a : ℝ := (u * (starRingEnd ℂ) ω₂).im / D
  set b : ℝ := (ω₁ * (starRingEnd ℂ) u).im / D
  have hu : u = (a : ℂ) * ω₁ + (b : ℂ) * ω₂ := by
    have hD' : -(ω₂.im * ω₁.re) + ω₂.re * ω₁.im ≠ 0 := by
      intro h; apply hD; simp only [D, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      linarith
    apply Complex.ext <;>
      simp only [a, b, D, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im] <;>
      field_simp <;> ring
  refine ⟨_, ⟨(Int.fract a, Int.fract b), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, rfl⟩, ?_⟩
  simp only
  rw [hu, Int.fract, Int.fract]
  push_cast
  have : ((a : ℂ) - (⌊a⌋ : ℂ)) * ω₁ + ((b : ℂ) - (⌊b⌋ : ℂ)) * ω₂ =
      (a : ℂ) * ω₁ + (b : ℂ) * ω₂ - (⌊a⌋ : ℤ) * ω₁ - (⌊b⌋ : ℤ) * ω₂ := by ring
  rw [this, h2.sub_int_mul_eq, h1.sub_int_mul_eq]

/-- An entire function with two real-linearly independent periods is constant.
Consequently, an entire Picard-type family normalized by `Λ(0, z) = 0` cannot
represent a nonzero `w(z)`. A nonzero derivative of the holomorphic period ratio guarantees
real-linear independence at some point of the open parameter domain. -/
private lemma not_painleveVI_picard_original_hyp {Λ : ℂ → ℂ → ℂ} {φ₁ φ₂ : ℂ → ℂ} {C₁ C₂ : ℂ}
    {U : Set ℂ}
    (hU : IsOpen U) (hΛ : ∀ z ∈ U, ∀ u, DifferentiableAt ℂ (Function.uncurry Λ) (u, z))
    (hΛ0 : ∀ z ∈ U, Λ 0 z = 0)
    (hper : ∀ z ∈ U, ∀ u, Λ (u + 2 * φ₁ z) z = Λ u z ∧ Λ (u + 2 * φ₂ z) z = Λ u z)
    (hφ : ∀ z ∈ U, ∀ φ ∈ ({φ₁, φ₂} : Set (ℂ → ℂ)), ContDiffAt ℂ 2 φ z ∧
      z * (1 - z) * iteratedDeriv 2 φ z + (1 - 2 * z) * deriv φ z - φ z / 4 = 0)
    (hind : ∀ z ∈ U, φ₁ z * deriv φ₂ z - φ₂ z * deriv φ₁ z ≠ 0)
    (hw : ∀ z ∈ U, Λ (C₁ * φ₁ z + C₂ * φ₂ z) z ∉ ({0, 1, z} : Set ℂ))
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) : False := by
  have hdiff : ∀ z ∈ U, DifferentiableAt ℂ φ₁ z ∧ DifferentiableAt ℂ φ₂ z := fun z hz =>
    ⟨(hφ z hz φ₁ (by simp)).1.differentiableAt (by norm_num),
      (hφ z hz φ₂ (by simp)).1.differentiableAt (by norm_num)⟩
  obtain ⟨z, hz, hD⟩ : ∃ z ∈ U, (φ₁ z * (starRingEnd ℂ) (φ₂ z)).im ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hev : ∀ᶠ z in 𝓝 z₀, (φ₁ z * (starRingEnd ℂ) (φ₂ z)).im = 0 := by
      filter_upwards [hU.mem_nhds hz₀] with z hz using hcon z hz
    by_cases h2 : φ₂ z₀ = 0
    · have h1 : φ₁ z₀ ≠ 0 := by
        intro h1; apply hind z₀ hz₀; simp [h1, h2]
      refine false_of_ratio_im_eq_zero (ψ₁ := φ₂) (ψ₂ := φ₁) (hdiff z₀ hz₀).2 (hdiff z₀ hz₀).1 h1
        ?_ ?_
      · intro h; apply hind z₀ hz₀; linear_combination -h
      · filter_upwards [hev] with z hz
        have : φ₂ z * (starRingEnd ℂ) (φ₁ z) =
            (starRingEnd ℂ) (φ₁ z * (starRingEnd ℂ) (φ₂ z)) := by simp [mul_comm]
        rw [this, Complex.conj_im, hz, neg_zero]
    · exact false_of_ratio_im_eq_zero (hdiff z₀ hz₀).1 (hdiff z₀ hz₀).2 h2 (hind z₀ hz₀) hev
  have hfd : Differentiable ℂ (fun u => Λ u z) := fun u => by
    have h : DifferentiableAt ℂ (fun u : ℂ => (u, z)) u :=
      differentiableAt_id.prodMk (differentiableAt_const z)
    have := DifferentiableAt.comp (g := Function.uncurry Λ) u (hΛ z hz u) h
    exact this
  have hD2 : ((2 * φ₁ z) * (starRingEnd ℂ) (2 * φ₂ z)).im ≠ 0 := by
    have : (2 * φ₁ z) * (starRingEnd ℂ) (2 * φ₂ z) =
        ((4 : ℝ) : ℂ) * (φ₁ z * (starRingEnd ℂ) (φ₂ z)) := by
      simp only [map_mul, map_ofNat]; push_cast; ring
    rw [this, Complex.im_ofReal_mul]
    exact mul_ne_zero (by norm_num) hD
  have hb := isBounded_range_of_two_periods hfd.continuous hD2 (fun u => (hper z hz u).1)
    (fun u => (hper z hz u).2)
  have hc := hfd.apply_eq_apply_of_bounded hb (C₁ * φ₁ z + C₂ * φ₂ z) 0
  apply hw z hz
  rw [hc, hΛ0 z hz]
  simp

/-- The lattice hypotheses `hL` and `he₁` of `painleveVI_picard` can be met at every
`z ∉ {0, 1}` (pointwise, with `C₁ = C₂ = 0`): a period pair with Picard's invariants
`g₂(z)`, `g₃(z)` exists (their discriminant is `z²(z-1)²/256`), and one of its half-periods `ω₀`
has `℘(ω₀) = -(1 + z)/12`, the root of `4x³ - g₂x - g₃` that corresponds to `Λ = 0`. -/
theorem picard_hypotheses_nonempty {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    ∃ L : PeriodPair, ∃ ω₀ : ℂ, L.g₂ = picardG₂ z ∧ L.g₃ = picardG₃ z ∧ ω₀ ∉ L.lattice ∧
      2 * ω₀ ∈ L.lattice ∧
      DLMF.Weierstrass.weierstrassPInvariants (picardG₂ z) (picardG₃ z) ω₀ = -(1 + z) / 12 := by
  have hΔ : picardG₂ z ^ 3 - 27 * picardG₃ z ^ 2 ≠ 0 := by
    have e : picardG₂ z ^ 3 - 27 * picardG₃ z ^ 2 = z ^ 2 * (z - 1) ^ 2 / 256 := by
      simp only [picardG₂, picardG₃]; ring
    rw [e]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ (sub_ne_zero.2 h1)))
      (by norm_num)
  obtain ⟨L, h2, h3⟩ := PeriodPair.exists_g₂_g₃_eq hΔ
  set H := DLMF.Weierstrass.halfPeriodsOf L with hH
  have hHL : H.periodPair.lattice = L.lattice := DLMF.Weierstrass.halfPeriodsOf_lattice L
  have hG : ∀ n, H.periodPair.G n = L.G n := by
    intro n
    simp only [PeriodPair.G]
    rw [← (Equiv.subtypeEquivRight (fun x => by rw [hHL]) :
      H.periodPair.lattice ≃ L.lattice).tsum_eq]
    rfl
  have hg2 : H.g₂ = picardG₂ z := by
    simp only [DLMF.Weierstrass.HalfPeriods.g₂, PeriodPair.g₂, hG]; exact h2
  have hg3 : H.g₃ = picardG₃ z := by
    simp only [DLMF.Weierstrass.HalfPeriods.g₃, PeriodPair.g₃, hG]; exact h3
  have hroot :
      (-(1 + z) / 12 - H.e 1) * (-(1 + z) / 12 - H.e 2) * (-(1 + z) / 12 - H.e 3) = 0 := by
    have hc := H.cubic_eq_mul (-(1 + z) / 12)
    rw [hg2, hg3] at hc
    have : 4 * (-(1 + z) / 12) ^ 3 - picardG₂ z * (-(1 + z) / 12) - picardG₃ z = 0 := by
      simp only [picardG₂, picardG₃]; ring
    rw [this] at hc
    linear_combination -hc / 4
  have key : ∃ j ∈ ({1, 2, 3} : Finset ℕ), H.e j = -(1 + z) / 12 := by
    rcases mul_eq_zero.1 hroot with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact ⟨1, by simp, (sub_eq_zero.1 h).symm⟩
      · exact ⟨2, by simp, (sub_eq_zero.1 h).symm⟩
    · exact ⟨3, by simp, (sub_eq_zero.1 h).symm⟩
  obtain ⟨j, hj, hej⟩ := key
  refine ⟨L, H.halfPeriod j, h2, h3, ?_, ?_, ?_⟩
  · rw [← hHL]; exact H.halfPeriod_notMem hj
  · rw [← hHL]; exact H.two_mul_halfPeriod_mem hj
  · rw [← h2, ← h3, DLMF.Weierstrass.weierstrassPInvariants_eq,
      DLMF.Weierstrass.weierstrassP_eq_of_lattice_eq L H.periodPair hHL.symm]
    exact hej

/-- **Picard's solution of `PVI`** (DLMF 32.10.32–32.10.34). For `z ∉ {0, 1}` let
`Λ(u, z) = 4℘(u + ω₀(z); g₂(z), g₃(z)) + (1 + z)/3` (`picardLambda`), the elliptic function
inverse to `u = ∫_0^Λ dt/√(t(t-1)(t-z))` (32.10.32): `(∂Λ/∂u)² = Λ(Λ-1)(Λ-z)`, `Λ(0, z) = 0`,
where `ω₀(z)` is the half-period with `℘(ω₀) = -(1 + z)/12`. Let `2φ₁(z)`, `2φ₂(z)` be a basis of
the period lattice of `Λ(·, z)` (`hL`), depending on `z` with `φ₁`, `φ₂` solutions of the
hypergeometric equation `z(1-z)φ'' + (1-2z)φ' - φ/4 = 0` (32.10.33, `hφ`). Then
`w(z) = Λ(C₁φ₁(z) + C₂φ₂(z), z)` (32.10.34) solves `PVI` with `(α, β, γ, δ) = (0, 0, 0, 1/2)` on
the open set `U`, provided `w` stays away from the poles of `Λ` and from `{0, 1, z}`.
(DLMF adds that the solution is essentially transcendental in both constants; that statement is
not formalized.) -/
@[dlmf 32.10.E32, dlmf 32.10.E33, dlmf 32.10.E34]
theorem painleveVI_picard {φ₁ φ₂ ω₀ : ℂ → ℂ} {C₁ C₂ : ℂ} {U : Set ℂ} (hU : IsOpen U)
    (h0 : ∀ z ∈ U, z ≠ 0) (h1 : ∀ z ∈ U, z ≠ 1)
    (hL : ∀ z ∈ U, ∃ L : PeriodPair, L.ω₁ = 2 * φ₁ z ∧ L.ω₂ = 2 * φ₂ z ∧
      L.g₂ = picardG₂ z ∧ L.g₃ = picardG₃ z ∧ ω₀ z ∉ L.lattice ∧ 2 * ω₀ z ∈ L.lattice ∧
      C₁ * φ₁ z + C₂ * φ₂ z + ω₀ z ∉ L.lattice)
    (he₁ : ∀ z ∈ U, DLMF.Weierstrass.weierstrassPInvariants (picardG₂ z) (picardG₃ z) (ω₀ z) =
      -(1 + z) / 12)
    (hφ : ∀ z ∈ U, ∀ φ ∈ ({φ₁, φ₂} : Set (ℂ → ℂ)), ContDiffAt ℂ 2 φ z ∧
      z * (1 - z) * iteratedDeriv 2 φ z + (1 - 2 * z) * deriv φ z - φ z / 4 = 0)
    (hw : ∀ z ∈ U, picardLambda (ω₀ z) (C₁ * φ₁ z + C₂ * φ₂ z) z ∉ ({0, 1, z} : Set ℂ)) :
    IsPainleveVIOn 0 0 0 (1 / 2)
      (fun z => picardLambda (ω₀ z) (C₁ * φ₁ z + C₂ * φ₂ z) z) U := by
  sorry

end DLMF.Painleve
