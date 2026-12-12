/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import DLMF.Core.Basic

/-!
# Definitions of the symmetric elliptic integrals

Domain predicates and the literal principal-power integrals defining Carlson's symmetric
elliptic integrals, following DLMF §§19.2(iv), 19.15–19.16.

## Main definitions

* `IsCarlsonArgument`, `CarlsonRFDomain`: admissible arguments and the domain of `R_F`
  (DLMF §19.16(i)).
* `IsNegReal`, `principalValueIoi`: negative real parameters and the Cauchy principal value of an
  integral over `(0, ∞)`.
* `carlsonRootProduct`: the product `s(t)` of square roots (DLMF 19.16.4).
* `symmetricEllipticRF`, `symmetricEllipticRJ`, `symmetricEllipticRG`, `symmetricEllipticRD`: the
  integrals `R_F`, `R_J`, `R_G`, `R_D` (DLMF 19.16.1, 19.16.2, 19.16.2_5, 19.16.5).
* `symmetricEllipticRC`: the integral `R_C(x, y)` (DLMF 19.2.17).

## Implementation notes

Negative real pole parameters use a Cauchy principal value. Divergent integrals and
nonexistent limits remain totalized; the theorem layer states convergence and branch
assumptions explicitly. The multivariate hypergeometric function `symmetricEllipticR` (DLMF
19.16.8), which is defined through Carlson's `R`-function in `lean-codes`, and the comparison
theorems with the Carlson functions are in `DLMF.EllipticIntegrals.Symmetric`.
-/

public noncomputable section
open Complex Set Filter MeasureTheory
open scoped Real Topology
namespace DLMF.EllipticIntegrals

/-! ### Domains and the Cauchy principal value -/

/-- DLMF §19.16(i): an admissible argument of a symmetric integral, `x ∈ ℂ \ (-∞, 0]` or
`x = 0` (that is, `x` is not a negative real number). -/
@[expose,
  dlmf 19.16.i]
def IsCarlsonArgument (x : ℂ) : Prop := x ∈ slitPlane ∨ x = 0

/-- The defining property of `IsCarlsonArgument`. -/
theorem isCarlsonArgument_iff (x : ℂ) :
    IsCarlsonArgument x ↔ x ∈ slitPlane ∨ x = 0 := Iff.rfl

/-- DLMF §19.16(i): the domain of `R_F(x, y, z)` and of the first three arguments of `R_J`:
admissible arguments, at most one of them zero. -/
@[expose,
  dlmf 19.16.i]
def CarlsonRFDomain (x y z : ℂ) : Prop :=
  IsCarlsonArgument x ∧ IsCarlsonArgument y ∧ IsCarlsonArgument z ∧
    (x = 0 → y ≠ 0 ∧ z ≠ 0) ∧ (y = 0 → z ≠ 0)

/-- The defining property of `CarlsonRFDomain`. -/
theorem carlsonRFDomain_iff (x y z : ℂ) :
    CarlsonRFDomain x y z ↔
      IsCarlsonArgument x ∧ IsCarlsonArgument y ∧ IsCarlsonArgument z ∧ (x = 0 → y ≠ 0 ∧ z ≠ 0) ∧
        (y = 0 → z ≠ 0) := Iff.rfl

/-- `p` is a negative real number (the case `p < 0` of DLMF, where principal values are
taken). -/
@[expose]
def IsNegReal (p : ℂ) : Prop := p.im = 0 ∧ p.re < 0

/-- The defining property of `IsNegReal`. -/
theorem isNegReal_iff (p : ℂ) :
    IsNegReal p ↔ p.im = 0 ∧ p.re < 0 := Iff.rfl

/-- The Cauchy principal value of `∫₀^∞ f` about an interior singular point `c > 0`:
`lim_{ε → 0+} ∫_{(0,∞) \ [c-ε, c+ε]} f`. Used for `R_J` with `p < 0` (DLMF §19.16(i)) and
`R_C` with `y < 0` (DLMF 19.2.17). If the limit does not exist the value is junk
(`limUnder`). For integrands integrable away from `c` it agrees with the shared
`DLMF.Core.principalValueIoi f 0 c` (`principalValueIoi_eq_principalValueIoi_core`). -/
@[expose]
def principalValueIoi (f : ℝ → ℂ) (c : ℝ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε => ∫ t in Ioi (0 : ℝ) \ Icc (c - ε) (c + ε), f t

/-- The defining equation of `principalValueIoi`. -/
theorem principalValueIoi_def (f : ℝ → ℂ) (c : ℝ) :
    principalValueIoi f c =
      limUnder (𝓝[>] (0 : ℝ)) fun ε => ∫ t in Ioi (0 : ℝ) \ Icc (c - ε) (c + ε), f t := rfl

/-- For an integrand that is integrable away from `c`, `principalValueIoi f c` (Lebesgue
integrals over `(0, ∞) \ [c - ε, c + ε]`) is the shared principal value
`DLMF.Core.principalValueIoi f 0 c`, whose right tails are improper integrals. Without the
integrability hypothesis the two notions differ: the shared one also covers right tails that
converge only conditionally. -/
theorem principalValueIoi_eq_principalValueIoi_core {f : ℝ → ℂ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ ε > 0, IntegrableOn f (Ioi 0 \ Icc (c - ε) (c + ε))) :
    principalValueIoi f c = DLMF.Core.principalValueIoi f 0 c := by
  rw [principalValueIoi_def, DLMF.Core.principalValueIoi_def]
  have h : (fun ε : ℝ => ∫ t in Ioi (0 : ℝ) \ Icc (c - ε) (c + ε), f t) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε => (∫ t in (0 : ℝ)..(c - ε), f t) + DLMF.Core.improperAtTop f (c + ε) := by
    filter_upwards [Ioo_mem_nhdsGT hc] with ε hε
    have hset : Ioi (0 : ℝ) \ Icc (c - ε) (c + ε) = Ioo 0 (c - ε) ∪ Ioi (c + ε) := by
      ext t
      simp only [Set.mem_sdiff, mem_Ioi, mem_Icc, mem_union, mem_Ioo, not_and_or, not_le]
      constructor
      · rintro ⟨h0, h | h⟩
        · exact Or.inl ⟨h0, h⟩
        · exact Or.inr h
      · rintro (⟨h0, h⟩ | h)
        · exact ⟨h0, Or.inl h⟩
        · exact ⟨by linarith [hε.1, hε.2], Or.inr h⟩
    have hdisj : Disjoint (Ioo (0 : ℝ) (c - ε)) (Ioi (c + ε)) := by
      rw [Set.disjoint_left]
      intro t ht ht'
      simp only [mem_Ioo, mem_Ioi] at ht ht'
      linarith [hε.1]
    have hI := hf ε hε.1
    rw [hset] at hI ⊢
    rw [setIntegral_union hdisj measurableSet_Ioi (hI.mono_set subset_union_left)
      (hI.mono_set subset_union_right)]
    congr 1
    · rw [intervalIntegral.integral_of_le (by linarith [hε.2]), integral_Ioc_eq_integral_Ioo]
    · exact ((DLMF.Core.hasIntegralAtTop_of_integrableOn
        (hI.mono_set subset_union_right)).limUnder_eq).symm
  rw [limUnder, limUnder, Filter.map_congr h]

/-! ### The symmetric integrals -/

/-- DLMF 19.16.4: `s(t) = √(t + x) √(t + y) √(t + z)`, principal square roots. -/
@[expose,
  dlmf 19.16.E4]
def carlsonRootProduct (x y z : ℂ) (t : ℝ) : ℂ :=
  ((t : ℂ) + x) ^ (1 / 2 : ℂ) * ((t : ℂ) + y) ^ (1 / 2 : ℂ) * ((t : ℂ) + z) ^ (1 / 2 : ℂ)

/-- DLMF 19.16.1: Carlson's symmetric integral of the first kind
`R_F(x, y, z) = (1/2) ∫₀^∞ dt / s(t)`, for `x, y, z ∈ ℂ \ (-∞, 0]`, at most one of them `0`
(`CarlsonRFDomain`). Off that domain the Lean integral is totalized. -/
@[expose,
  dlmf 19.16.E1]
def symmetricEllipticRF (x y z : ℂ) : ℂ :=
  (1 / 2) * ∫ t in Ioi (0 : ℝ), (carlsonRootProduct x y z t)⁻¹

/-- The defining equation of `symmetricEllipticRF`. -/
theorem symmetricEllipticRF_def (x y z : ℂ) :
    symmetricEllipticRF x y z = (1 / 2) * ∫ t in Ioi (0 : ℝ), (carlsonRootProduct x y z t)⁻¹ := rfl

/-- DLMF 19.16.2: Carlson's symmetric integral of the third kind
`R_J(x, y, z, p) = (3/2) ∫₀^∞ dt / (s(t) (t + p))`, `p ≠ 0`, with `x, y, z` as for `R_F`.
**When `p` is real and negative the Cauchy principal value is taken** (about `t = -p`). -/
@[expose,
  dlmf 19.16.E2]
def symmetricEllipticRJ (x y z p : ℂ) : ℂ := by
  classical
  exact (3 / 2) *
    if IsNegReal p then
      principalValueIoi (fun t => (carlsonRootProduct x y z t * ((t : ℂ) + p))⁻¹) (-p.re)
    else ∫ t in Ioi (0 : ℝ), (carlsonRootProduct x y z t * ((t : ℂ) + p))⁻¹

open Classical in
/-- The defining equation of `symmetricEllipticRJ`. -/
theorem symmetricEllipticRJ_def (x y z p : ℂ) :
    symmetricEllipticRJ x y z p = (3 / 2) *
      if IsNegReal p then
        principalValueIoi (fun t => (carlsonRootProduct x y z t * ((t : ℂ) + p))⁻¹) (-p.re)
      else ∫ t in Ioi (0 : ℝ), (carlsonRootProduct x y z t * ((t : ℂ) + p))⁻¹ := rfl

/-- DLMF 19.16.2_5: Carlson's symmetric integral of the second kind
`R_G(x, y, z) = (1/4) ∫₀^∞ s(t)⁻¹ (x/(t+x) + y/(t+y) + z/(t+z)) t dt`, for admissible
`x, y, z` (any number of them may vanish). -/
@[expose,
  dlmf 19.16.E2_5]
def symmetricEllipticRG (x y z : ℂ) : ℂ :=
  (1 / 4) * ∫ t in Ioi (0 : ℝ),
    (carlsonRootProduct x y z t)⁻¹ * (x / ((t : ℂ) + x) + y / ((t : ℂ) + y) + z / ((t : ℂ) + z)) * t

/-- DLMF 19.16.5: `R_D(x, y, z) = R_J(x, y, z, z)`, symmetric only in `x, y`; `z ≠ 0`. -/
@[expose,
  dlmf 19.16.E5]
def symmetricEllipticRD (x y z : ℂ) : ℂ := symmetricEllipticRJ x y z z

/-- The defining equation of `symmetricEllipticRD`. -/
theorem symmetricEllipticRD_def (x y z : ℂ) :
    symmetricEllipticRD x y z = symmetricEllipticRJ x y z z := rfl

/-- DLMF 19.2.17: `R_C(x, y) = (1/2) ∫₀^∞ dt / (√(t + x) (t + y))` for `x ∈ ℂ \ (-∞, 0)`,
`y ≠ 0`; **the Cauchy principal value is taken if `y < 0`**. -/
@[expose]
def symmetricEllipticRC (x y : ℂ) : ℂ := by
  classical
  exact (1 / 2) *
    if IsNegReal y then
      principalValueIoi (fun t => (((t : ℂ) + x) ^ (1 / 2 : ℂ) * ((t : ℂ) + y))⁻¹) (-y.re)
    else ∫ t in Ioi (0 : ℝ), (((t : ℂ) + x) ^ (1 / 2 : ℂ) * ((t : ℂ) + y))⁻¹

open Classical in
/-- The defining equation of `symmetricEllipticRC`. -/
theorem symmetricEllipticRC_def (x y : ℂ) :
    symmetricEllipticRC x y = (1 / 2) *
      if IsNegReal y then
        principalValueIoi (fun t => (((t : ℂ) + x) ^ (1 / 2 : ℂ) * ((t : ℂ) + y))⁻¹) (-y.re)
      else ∫ t in Ioi (0 : ℝ), (((t : ℂ) + x) ^ (1 / 2 : ℂ) * ((t : ℂ) + y))⁻¹ := rfl

end DLMF.EllipticIntegrals
