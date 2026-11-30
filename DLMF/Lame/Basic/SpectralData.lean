/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Lame.Basic.Equations

/-!
# Lamé boundary conditions, eigenvalues and normalized eigenfunctions

The four Sturm–Liouville problems of Table 29.3.2 on `[0, K]`, their eigenvalues `a^m_ν(k²)`,
`b^m_ν(k²)` and the normalized eigenfunctions `Ec^m_ν(x, k²)`, `Es^m_ν(x, k²)` for real `x`
(DLMF §29.3).

## Main definitions

* `Real.LameBoundary`: the Neumann or Dirichlet boundary conditions at `0` and `K = K(k)`.
* `Real.IsLameEigenfunction`, `Real.lameSpectrum`: eigenfunctions and the spectrum of a problem.
* `Real.IsNthLameEigenvalue`, `Real.lameEigenvalue`: the `j`th eigenvalue (counting from `0`).
* `Real.lameA`, `Real.lameB`: the eigenvalues `a^m_ν(k²)` and `b^m_ν(k²)` (Table 29.3.1).
* `Real.IsNormalizedLameEigenfunction`, `Real.lameEigenfunction`: the normalized `j`th
  eigenfunction.
* `Real.lameEc`, `Real.lameEs`: the Lamé functions `Ec^m_ν(x, k²)` and `Es^m_ν(x, k²)`.

## Implementation notes

`Real.lameEigenvalue ν k odd0 oddK j` is the unique `h` in the spectrum of the problem with
boundary types `odd0`, `oddK` (Neumann `w' = 0`, "even", or Dirichlet `w = 0`, "odd") with
exactly `j` spectral points below it (`if h : ∃! … then … else 0`; **definition by choice**;
existence and ordering of the spectrum are `Real.lameEigenvalue_spec`). Then
`a^{2m} = (even, even, m)`, `a^{2m+1} = (odd, even, m)`, `b^{2m+1} = (even, odd, m)`,
`b^{2m+2} = (odd, odd, m)`; the superscript of DLMF is the natural number argument, and `b^0`
is not used.

`Real.lameEigenfunction ν k odd0 oddK j` is the unique real eigenfunction for that eigenvalue
normalized by 29.3.18, `∫₀^K dn(x, k) w(x)² dx = π/4`, with the sign rule of §29.3(v)
(`w(K) > 0` for `Ec`, `w'(K) < 0` for `Es`); **definition by choice**, with existence and
uniqueness `Real.lameEigenfunction_spec`. Lamé functions are real-variable functions here:
DLMF's eigenvalue problem, normalization, orthogonality, Fourier series in `φ` and integral
equations are all on the real line. The Lamé polynomials (§29.12), which are meromorphic in
`z`, are explicit complex functions in `DLMF.Lame.Polynomials.Basic`.
-/

public noncomputable section

open Complex DLMF.JacobiElliptic DLMF.Elliptic Set Filter
open scoped Real Topology

namespace DLMF.Lame

/-! ### The eigenvalue problems (§29.3) -/

/-- The boundary conditions of Table 29.3.2 on `[0, K]`, `K = K(k)`: at `x = 0`, `w(0) = 0` if
`odd0` and `w'(0) = 0` otherwise; at `x = K`, `w(K) = 0` if `oddK` and `w'(K) = 0` otherwise. -/
@[expose]
def Real.LameBoundary (k : ℝ) (odd0 oddK : Bool) (w : ℝ → ℝ) : Prop :=
  (if odd0 then w 0 = 0 else deriv w 0 = 0) ∧
    (if oddK then w (Real.completeEllipticKOfParameter (k ^ 2)) = 0 else
        deriv w (Real.completeEllipticKOfParameter (k ^ 2)) = 0)

/-- `Real.LameBoundary` holds exactly when its defining condition holds. -/
theorem Real.lameBoundary_iff (k : ℝ) (odd0 oddK : Bool) (w : ℝ → ℝ) :
    Real.LameBoundary k odd0 oddK w ↔
      (if odd0 then w 0 = 0 else deriv w 0 = 0) ∧
        (if oddK then w (Real.completeEllipticKOfParameter (k ^ 2)) = 0 else
            deriv w (Real.completeEllipticKOfParameter (k ^ 2)) = 0) := Iff.rfl

/-- `w` is an eigenfunction of the Lamé problem with eigenvalue `h` and boundary types
`odd0`, `oddK` (Table 29.3.2): a nonzero real solution of 29.2.1 satisfying the boundary
conditions. -/
@[expose]
def Real.IsLameEigenfunction (h ν k : ℝ) (odd0 oddK : Bool) (w : ℝ → ℝ) : Prop :=
  Real.IsLameSolution h ν k w ∧ Real.LameBoundary k odd0 oddK w ∧ w ≠ 0

/-- `Real.IsLameEigenfunction` holds exactly when its defining condition holds. -/
theorem Real.isLameEigenfunction_iff (h ν k : ℝ) (odd0 oddK : Bool) (w : ℝ → ℝ) :
    Real.IsLameEigenfunction h ν k odd0 oddK w ↔
      Real.IsLameSolution h ν k w ∧ Real.LameBoundary k odd0 oddK w ∧ w ≠ 0 := Iff.rfl

/-- The spectrum of the Lamé problem with boundary types `odd0`, `oddK` (§29.3(i)). -/
@[expose]
def Real.lameSpectrum (ν k : ℝ) (odd0 oddK : Bool) : Set ℝ :=
  {h | ∃ w, Real.IsLameEigenfunction h ν k odd0 oddK w}

/-- The defining formula of `Real.lameSpectrum`. -/
theorem Real.lameSpectrum_def (ν k : ℝ) (odd0 oddK : Bool) :
    Real.lameSpectrum ν k odd0 oddK = {h | ∃ w, Real.IsLameEigenfunction h ν k odd0 oddK w} := rfl

/-- `h` is the `j`th eigenvalue (counting from `0`) of the problem `odd0`, `oddK`: it lies in
the spectrum and exactly `j` points of the spectrum lie below it. -/
@[expose]
def Real.IsNthLameEigenvalue (ν k : ℝ) (odd0 oddK : Bool) (j : ℕ) (h : ℝ) : Prop :=
  h ∈ Real.lameSpectrum ν k odd0 oddK ∧ (Real.lameSpectrum ν k odd0 oddK ∩ Set.Iio h).Finite ∧
    (Real.lameSpectrum ν k odd0 oddK ∩ Set.Iio h).ncard = j

/-- `Real.IsNthLameEigenvalue` holds exactly when its defining condition holds. -/
theorem Real.isNthLameEigenvalue_iff (ν k : ℝ) (odd0 oddK : Bool) (j : ℕ) (h : ℝ) :
    Real.IsNthLameEigenvalue ν k odd0 oddK j h ↔
      h ∈ Real.lameSpectrum ν k odd0 oddK ∧ (Real.lameSpectrum ν k odd0 oddK ∩ Set.Iio h).Finite ∧
        (Real.lameSpectrum ν k odd0 oddK ∩ Set.Iio h).ncard = j := Iff.rfl

/-- The `j`th eigenvalue of the Lamé problem with boundary types `odd0`, `oddK` (§29.3(i)),
defined by choice as the unique `h` with `IsNthLameEigenvalue` (junk value `0` if there is
none; existence is `Real.lameEigenvalue_spec`). -/
@[expose]
def Real.lameEigenvalue (ν k : ℝ) (odd0 oddK : Bool) (j : ℕ) : ℝ :=
  open Classical in
  if hx : ∃! h, Real.IsNthLameEigenvalue ν k odd0 oddK j h then hx.exists.choose else 0

/-- The defining formula of `Real.lameEigenvalue`. -/
theorem Real.lameEigenvalue_def (ν k : ℝ) (odd0 oddK : Bool) (j : ℕ) :
    Real.lameEigenvalue ν k odd0 oddK j =
      open Classical in
      if hx : ∃! h, Real.IsNthLameEigenvalue ν k odd0 oddK j h then hx.exists.choose else 0 := rfl

/-- The eigenvalue `a^m_ν(k²)` (DLMF §29.3(i), Table 29.3.1): `a^{2j}` is the `j`th eigenvalue
of the problem `w'(0) = w'(K) = 0`, `a^{2j+1}` that of `w(0) = w'(K) = 0`. -/
@[expose,
  dlmf 29.3.i]
def Real.lameA (ν : ℝ) (m : ℕ) (k : ℝ) : ℝ := Real.lameEigenvalue ν k m.bodd false (m / 2)

/-- The defining formula of `Real.lameA`. -/
theorem Real.lameA_def (ν : ℝ) (m : ℕ) (k : ℝ) :
    Real.lameA ν m k = Real.lameEigenvalue ν k m.bodd false (m / 2) := rfl

/-- The eigenvalue `b^m_ν(k²)`, `m ≥ 1` (DLMF §29.3(i), Table 29.3.1): `b^{2j+1}` is the `j`th
eigenvalue of the problem `w'(0) = w(K) = 0`, `b^{2j+2}` that of `w(0) = w(K) = 0`. The value
at `m = 0` is not used. -/
@[expose,
  dlmf 29.3.i]
def Real.lameB (ν : ℝ) (m : ℕ) (k : ℝ) : ℝ :=
  Real.lameEigenvalue ν k (!m.bodd) true ((m - 1) / 2)

/-- The defining formula of `Real.lameB`. -/
theorem Real.lameB_def (ν : ℝ) (m : ℕ) (k : ℝ) :
    Real.lameB ν m k = Real.lameEigenvalue ν k (!m.bodd) true ((m - 1) / 2) := rfl

/-- `w` is the normalized `j`th eigenfunction of the problem `odd0`, `oddK`: an eigenfunction
for `Real.lameEigenvalue ν k odd0 oddK j`, normalized by DLMF 29.3.18,
`∫₀^K dn(x, k) w(x)² dx = π/4`, with the sign rule of §29.3(v): `w(K) > 0` if `w'(K) = 0`
(`Ec`) and `w'(K) < 0` if `w(K) = 0` (`Es`). -/
@[expose]
def Real.IsNormalizedLameEigenfunction (ν k : ℝ) (odd0 oddK : Bool) (j : ℕ) (w : ℝ → ℝ) :
    Prop :=
  Real.IsLameEigenfunction (Real.lameEigenvalue ν k odd0 oddK j) ν k odd0 oddK w ∧
    ∫ x in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2), Real.jacobiDnOfParameter x (k ^ 2) *
        w x ^ 2 = π / 4 ∧
    (if oddK then deriv w (Real.completeEllipticKOfParameter (k ^ 2)) < 0 else 0 <
        w (Real.completeEllipticKOfParameter (k ^ 2)))

/-- `Real.IsNormalizedLameEigenfunction` holds exactly when its defining condition holds. -/
theorem Real.isNormalizedLameEigenfunction_iff (ν k : ℝ) (odd0 oddK : Bool) (j : ℕ)
    (w : ℝ → ℝ) :
    Real.IsNormalizedLameEigenfunction ν k odd0 oddK j w ↔
      Real.IsLameEigenfunction (Real.lameEigenvalue ν k odd0 oddK j) ν k odd0 oddK w ∧
        ∫ x in (0 : ℝ)..Real.completeEllipticKOfParameter (k ^ 2),
            Real.jacobiDnOfParameter x (k ^ 2) * w x ^ 2 = π / 4 ∧
        (if oddK then deriv w (Real.completeEllipticKOfParameter (k ^ 2)) < 0 else 0 <
            w (Real.completeEllipticKOfParameter (k ^ 2))) := Iff.rfl

/-- The normalized `j`th eigenfunction of the Lamé problem `odd0`, `oddK`, defined by choice
(junk value `0` if it does not exist uniquely; see `Real.lameEigenfunction_spec`). -/
@[expose]
def Real.lameEigenfunction (ν k : ℝ) (odd0 oddK : Bool) (j : ℕ) : ℝ → ℝ :=
  open Classical in
  if hx : ∃! w, Real.IsNormalizedLameEigenfunction ν k odd0 oddK j w then hx.exists.choose
  else 0

/-- The defining formula of `Real.lameEigenfunction`. -/
theorem Real.lameEigenfunction_def (ν k : ℝ) (odd0 oddK : Bool) (j : ℕ) :
    Real.lameEigenfunction ν k odd0 oddK j =
      open Classical in
      if hx : ∃! w, Real.IsNormalizedLameEigenfunction ν k odd0 oddK j w then hx.exists.choose
      else 0 := rfl

/-- The Lamé function `Ec^m_ν(x, k²)` for real `x` (DLMF §29.3(iv), Table 29.3.2): the
eigenfunction for `a^m_ν(k²)`, normalized by 29.3.18 and `Ec^m_ν(K, k²) > 0`. -/
@[expose,
  dlmf 29.3.iv]
def Real.lameEc (ν : ℝ) (m : ℕ) (x k : ℝ) : ℝ :=
  Real.lameEigenfunction ν k m.bodd false (m / 2) x

/-- The defining formula of `Real.lameEc`. -/
theorem Real.lameEc_def (ν : ℝ) (m : ℕ) (x k : ℝ) :
    Real.lameEc ν m x k = Real.lameEigenfunction ν k m.bodd false (m / 2) x := rfl

/-- The Lamé function `Es^m_ν(x, k²)`, `m ≥ 1`, for real `x` (DLMF §29.3(iv), Table 29.3.2):
the eigenfunction for `b^m_ν(k²)`, normalized by 29.3.18 and `dEs^m_ν(z, k²)/dz < 0` at
`z = K`. -/
@[expose,
  dlmf 29.3.iv]
def Real.lameEs (ν : ℝ) (m : ℕ) (x k : ℝ) : ℝ :=
  Real.lameEigenfunction ν k (!m.bodd) true ((m - 1) / 2) x

/-- The defining formula of `Real.lameEs`. -/
theorem Real.lameEs_def (ν : ℝ) (m : ℕ) (x k : ℝ) :
    Real.lameEs ν m x k = Real.lameEigenfunction ν k (!m.bodd) true ((m - 1) / 2) x := rfl

end DLMF.Lame
