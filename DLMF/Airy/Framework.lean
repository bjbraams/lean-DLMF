/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.Definitions
public import DLMF.Core.Basic

/-!
# Conventions for the Airy functions

Oriented ray, arc and contour integrals, principal
values, the Airy variable `ζ` with its logarithm, the sector filter, Bessel functions on the
logarithmic plane and numerically satisfactory pairs, as used throughout DLMF §9.2 and
§§9.4–9.14.

## Main definitions

* `improperAtBot`, `rayIntegral`, `arcIntegral`, `contourIntegral`: improper and contour
  integrals.
* `principalValueIoi`, `HasPrincipalValueIoi`: Cauchy principal values on the half-line.
* `airyZetaComplex`: the principal Airy change of variable `ζ = (2/3) z^{3/2}`
  (DLMF 9.6.1, 9.7.1).
* `airyLogZeta`: the logarithm of `ζ` inherited from the logarithm of `z`.
* `airySector`: uniform approach to infinity in a closed sector.
* `airyBesselIOnLog`, `airyBesselJOnLog`, `airyBesselKOnLog`, `airyBesselYOnLog`,
  `airyHankel1OnLog`, `airyHankel2OnLog`: Bessel functions on the logarithmic plane.
* `IsWellConditionedPairOn`: a quantitative notion of a numerically satisfactory pair.

## Implementation notes

Oscillatory integrals are stated as limits of finite integrals, not as totalized Bochner
integrals. Complex powers of the Bessel argument use an explicit logarithmic coordinate,
so that the substitution `ζ = 2 z^(3/2)/3` retains its analytically continued branch.
The sector filter contains the whole closed sector, hence Big-O statements are uniform
there. Improper convergence and straight-segment primitives use the canonical definitions
in `DLMF.Core.Basic`.
-/

public noncomputable section
open Complex Filter Set MeasureTheory
open scoped Real Topology
open DLMF.Core

namespace DLMF.Airy

/-- The totalized value of an improper integral with infinite lower endpoint. -/
@[expose]
def improperAtBot (f : ℝ → ℂ) (b : ℝ) : ℂ :=
  limUnder atBot (fun R : ℝ => ∫ t in R..b, f t)

/-- An oriented ray integral with its Jacobian, starting at radius `r`. -/
@[expose]
def rayIntegral (f : ℂ → ℂ) (θ r : ℝ) : ℂ :=
  ∫ t : ℝ in Ioi r, exp (θ * I) * f ((t : ℂ) * exp (θ * I))
/-- A unit-circle arc, with its oriented tangent. -/
@[expose]
def arcIntegral (f : ℂ → ℂ) (α β : ℝ) : ℂ :=
  ∫ θ : ℝ in α..β, I * exp (θ * I) * f (exp (θ * I))
/-- A contour from infinity at angle `α` to infinity at angle `β`, avoiding zero at radius one. -/
@[expose]
def contourIntegral (f : ℂ → ℂ) (α β : ℝ) : ℂ :=
  -rayIntegral f α 1 + arcIntegral f α β + rayIntegral f β 1
/-- Symmetric Cauchy principal value on the positive half-line at the interior pole `a`. -/
@[expose]
def principalValueIoi (f : ℝ → ℂ) (a : ℝ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun ε =>
    (∫ t in (0 : ℝ)..(a - ε), f t) + improperAtTop f (a + ε))

/-- Symmetric principal value on the positive half-line with integrable truncations. -/
abbrev HasPrincipalValueIoi (f : ℝ → ℂ) (a : ℝ) (v : ℂ) : Prop :=
  DLMF.Core.HasPrincipalValueIoi f 0 a v

/-- Principal Airy change of variable. -/
@[expose,
  dlmf 9.6.E1, dlmf 9.7.E1]
def airyZetaComplex (z : ℂ) : ℂ := 2 / 3 * z ^ (3 / 2 : ℂ)
/-- The logarithm of ζ inherited from the logarithm of z, before reduction modulo `2πi`. -/
@[expose]
def airyLogZeta (z : ℂ) : ℂ := log (2 / 3 : ℂ) + 3 / 2 * log z
/-- Uniform approach to infinity in a closed sector of half-angle `α`. -/
abbrev airySector (α : ℝ) : Filter ℂ := DLMF.Core.sector α

/-- The modified Bessel I function on its logarithmic argument plane. -/
abbrev airyBesselIOnLog (ν w : ℂ) : ℂ := DLMF.Bessel.besselIOnLog ν w
/-- The Bessel function `J_ν(e^w) = e^{ν(w - log 2)} ₀F̃₁(;ν+1;-e^{2w}/4)` on its logarithmic
argument plane; it equals `DLMF.Bessel.besselJOnLog` for all `ν, w`
(`airyBesselJOnLog_eq_besselJOnLog`). -/
@[expose]
def airyBesselJOnLog (ν w : ℂ) : ℂ :=
  exp (ν * (w - log 2)) * regularizedHGFun ∅ {ν + 1} (-exp (2 * w) / 4)
/-- `K_ν` on the logarithmic plane, `π (I_{-ν} - I_ν)/(2 sin νπ)`, for nonintegral `ν`; all
orders used in §9.6 (`±1/3`, `±2/3`) are nonintegral. At integer `ν` the denominator is
`sin 0 = 0` and the value is the junk `0`; the canonical `DLMF.Bessel.besselKOnLog` takes the
order limit there and agrees with this function at every nonintegral order
(`airyBesselKOnLog_eq_besselKOnLog`). -/
@[expose]
def airyBesselKOnLog (ν w : ℂ) : ℂ :=
  π / (2 * sin (π * ν)) * (airyBesselIOnLog (-ν) w - airyBesselIOnLog ν w)
/-- `Y_ν` on the logarithmic plane, `(cos νπ J_ν - J_{-ν})/sin νπ`, for nonintegral `ν`. At
integer `ν` the value is the junk `0` (division by `sin 0`); the canonical
`DLMF.Bessel.besselYOnLog` agrees at every nonintegral order
(`airyBesselYOnLog_eq_besselYOnLog`). -/
@[expose]
def airyBesselYOnLog (ν w : ℂ) : ℂ :=
  (cos (π * ν) * airyBesselJOnLog ν w - airyBesselJOnLog (-ν) w) / sin (π * ν)
/-- Hankel's `H^{(1)}_ν = J_ν + i Y_ν` on the logarithmic plane, at nonintegral order. -/
@[expose]
def airyHankel1OnLog (ν w : ℂ) : ℂ := airyBesselJOnLog ν w + I * airyBesselYOnLog ν w
/-- Hankel's `H^{(2)}_ν = J_ν - i Y_ν` on the logarithmic plane, at nonintegral order. -/
@[expose]
def airyHankel2OnLog (ν w : ℂ) : ℂ := airyBesselJOnLog ν w - I * airyBesselYOnLog ν w

/-- A basis is uniformly separated in its value/derivative matrix after column normalization.
This quantitative version of numerical independence also accommodates oscillatory pairs. -/
@[expose]
def IsWellConditionedPairOn (f g : ℂ → ℂ) (s : Set ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ z ∈ s,
    ‖f z‖ * ‖deriv g z‖ + ‖deriv f z‖ * ‖g z‖ ≤
      C * ‖f z * deriv g z - deriv f z * g z‖

/-! ### Defining lemmas and bridges to the canonical Bessel functions -/

/-- The defining formula of `improperAtBot`. -/
theorem improperAtBot_def (f : ℝ → ℂ) (b : ℝ) :
    improperAtBot f b = limUnder atBot (fun R : ℝ => ∫ t in R..b, f t) := rfl

/-- The defining formula of `rayIntegral`. -/
theorem rayIntegral_def (f : ℂ → ℂ) (θ r : ℝ) :
    rayIntegral f θ r = ∫ t : ℝ in Ioi r, exp (θ * I) * f ((t : ℂ) * exp (θ * I)) := rfl

/-- The defining formula of `arcIntegral`. -/
theorem arcIntegral_def (f : ℂ → ℂ) (α β : ℝ) :
    arcIntegral f α β = ∫ θ : ℝ in α..β, I * exp (θ * I) * f (exp (θ * I)) := rfl

/-- The defining formula of `contourIntegral`. -/
theorem contourIntegral_def (f : ℂ → ℂ) (α β : ℝ) :
    contourIntegral f α β = -rayIntegral f α 1 + arcIntegral f α β + rayIntegral f β 1 := rfl

/-- The defining formula of `principalValueIoi`. -/
theorem principalValueIoi_def (f : ℝ → ℂ) (a : ℝ) :
    principalValueIoi f a = limUnder (𝓝[>] (0 : ℝ)) (fun ε =>
      (∫ t in (0 : ℝ)..(a - ε), f t) + improperAtTop f (a + ε)) := rfl

/-- `ζ = (2/3) z^{3/2}` with the principal power (DLMF 9.6.1, 9.7.1). -/
theorem airyZetaComplex_def (z : ℂ) : airyZetaComplex z = 2 / 3 * z ^ (3 / 2 : ℂ) := rfl

/-- `log ζ = log(2/3) + (3/2) log z`, before reduction modulo `2πi`. -/
theorem airyLogZeta_def (z : ℂ) : airyLogZeta z = log (2 / 3 : ℂ) + 3 / 2 * log z := rfl

/-- The defining series of `airyBesselJOnLog`. -/
theorem airyBesselJOnLog_def (ν w : ℂ) :
    airyBesselJOnLog ν w = exp (ν * (w - log 2)) * regularizedHGFun ∅ {ν + 1} (-exp (2 * w) / 4) :=
  rfl

/-- The defining connection formula of `airyBesselKOnLog`. -/
theorem airyBesselKOnLog_def (ν w : ℂ) :
    airyBesselKOnLog ν w =
      π / (2 * sin (π * ν)) * (airyBesselIOnLog (-ν) w - airyBesselIOnLog ν w) := rfl

/-- The defining connection formula of `airyBesselYOnLog`. -/
theorem airyBesselYOnLog_def (ν w : ℂ) :
    airyBesselYOnLog ν w =
      (cos (π * ν) * airyBesselJOnLog ν w - airyBesselJOnLog (-ν) w) / sin (π * ν) := rfl

/-- The defining formula of `airyHankel1OnLog`. -/
theorem airyHankel1OnLog_def (ν w : ℂ) :
    airyHankel1OnLog ν w = airyBesselJOnLog ν w + I * airyBesselYOnLog ν w := rfl

/-- The defining formula of `airyHankel2OnLog`. -/
theorem airyHankel2OnLog_def (ν w : ℂ) :
    airyHankel2OnLog ν w = airyBesselJOnLog ν w - I * airyBesselYOnLog ν w := rfl

/-- The defining property of `IsWellConditionedPairOn`. -/
theorem isWellConditionedPairOn_iff (f g : ℂ → ℂ) (s : Set ℂ) :
    IsWellConditionedPairOn f g s ↔ ∃ C : ℝ, 0 < C ∧ ∀ z ∈ s,
      ‖f z‖ * ‖deriv g z‖ + ‖deriv f z‖ * ‖g z‖ ≤
        C * ‖f z * deriv g z - deriv f z * g z‖ := Iff.rfl

/-- `airyBesselJOnLog` is the canonical `DLMF.Bessel.besselJOnLog`, for all `ν, w`. -/
theorem airyBesselJOnLog_eq_besselJOnLog (ν w : ℂ) :
    airyBesselJOnLog ν w = DLMF.Bessel.besselJOnLog ν w := by
  have h₂ : (Real.log 2 : ℂ) = log 2 := by
    rw [Complex.ofReal_log (by norm_num)]
    norm_num
  have he : -cexp (2 * w) / 4 = -(cexp w / 2) ^ 2 := by
    rw [div_pow, ← Complex.exp_nat_mul]
    push_cast
    ring
  rw [airyBesselJOnLog_def, DLMF.Bessel.besselJOnLog_def, h₂, he]

/-- At nonintegral order, `airyBesselYOnLog` is the canonical `DLMF.Bessel.besselYOnLog`. -/
theorem airyBesselYOnLog_eq_besselYOnLog {ν : ℂ} (hν : ∀ k : ℤ, ν ≠ k) (w : ℂ) :
    airyBesselYOnLog ν w = DLMF.Bessel.besselYOnLog ν w := by
  rw [DLMF.Bessel.besselYOnLog_of_not_int hν, airyBesselYOnLog_def,
    airyBesselJOnLog_eq_besselJOnLog, airyBesselJOnLog_eq_besselJOnLog, mul_comm (π : ℂ) ν,
    mul_comm (cos _)]

/-- At nonintegral order, `airyBesselKOnLog` is the canonical `DLMF.Bessel.besselKOnLog`. -/
theorem airyBesselKOnLog_eq_besselKOnLog {ν : ℂ} (hν : ∀ k : ℤ, ν ≠ k) (w : ℂ) :
    airyBesselKOnLog ν w = DLMF.Bessel.besselKOnLog ν w := by
  rw [DLMF.Bessel.besselKOnLog_of_not_int hν, airyBesselKOnLog_def, mul_comm (π : ℂ) ν]
  ring

/-- At nonintegral order, `airyHankel1OnLog` is the canonical `DLMF.Bessel.hankelH1OnLog`. -/
theorem airyHankel1OnLog_eq_hankelH1OnLog {ν : ℂ} (hν : ∀ k : ℤ, ν ≠ k) (w : ℂ) :
    airyHankel1OnLog ν w = DLMF.Bessel.hankelH1OnLog ν w := by
  rw [airyHankel1OnLog_def, DLMF.Bessel.hankelH1OnLog_def, airyBesselJOnLog_eq_besselJOnLog,
    airyBesselYOnLog_eq_besselYOnLog hν]

/-- At nonintegral order, `airyHankel2OnLog` is the canonical `DLMF.Bessel.hankelH2OnLog`. -/
theorem airyHankel2OnLog_eq_hankelH2OnLog {ν : ℂ} (hν : ∀ k : ℤ, ν ≠ k) (w : ℂ) :
    airyHankel2OnLog ν w = DLMF.Bessel.hankelH2OnLog ν w := by
  rw [airyHankel2OnLog_def, DLMF.Bessel.hankelH2OnLog_def, airyBesselJOnLog_eq_besselJOnLog,
    airyBesselYOnLog_eq_besselYOnLog hν]

end DLMF.Airy
