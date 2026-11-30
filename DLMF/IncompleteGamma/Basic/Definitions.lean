/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Statistical.Basic.IncompleteGamma
public import DLMF.Core.Basic
public import DLMF.Confluent.Basic.IncompleteGamma

/-!
# Continued incomplete Gamma functions: definitions (DLMF §8.2)

The incomplete Gamma functions on the logarithmic plane and the continued normalized functions
`P` and `Q` of DLMF 8.2.4. Throughout, `γ*(a, z) = e^{-z} 𝐌(1, a+1, z)` is Tricomi's entire
function `DLMF.Statistical.tricomiIncompleteGamma` (DLMF 8.2.7), `z^a` is the principal power and
a point `w` of the logarithmic plane stands for `z = e^w` with the chosen logarithm `w`. Their
analytic and differential properties are in `DLMF.IncompleteGamma.ContinuedProperties`.

## Main definitions

* `upperIncompleteGammaOnLog`, `lowerIncompleteGammaOnLog`: `Γ(a, z)` and `γ(a, z)` on the
  logarithmic plane.
* `regularizedGammaOnLog`, `regularizedIncompleteGammaQOnLog`: `P` and `Q` on the logarithmic
  plane.
* `regularizedGamma`, `regularizedIncompleteGammaQ`: the analytically continued `P` and `Q`,
  DLMF 8.2.4, on the principal branch.

Each definition has an unfolding lemma `…_def`.

## Main results

* `regularizedGamma_add_regularizedIncompleteGammaQ'`,
  `regularizedGamma_add_regularizedIncompleteGammaQ`: `P + Q = 1` (DLMF 8.2.5).
* `regularizedGammaOnLog_log`: the logarithmic-plane `P` at the principal logarithm.
-/

public noncomputable section

open Complex DLMF.Statistical DLMF
open scoped Real Topology Nat

open DLMF.Core

namespace DLMF.Confluent

/-- The upper incomplete Gamma function `Γ(a, z) = ∫_z^∞ t^{a-1} e^{-t} dt` on the logarithmic
plane, at the point `z = e^w` with logarithm `w`: the principal value `Γ(a, e^w)` minus the
integral of `e^{au - e^u}` along the segment from the principal logarithm `log (e^w)` to `w`. It
is defined for every complex `a`, including the integers. On the principal sheet
(`Im w ∈ (-π, π]`) it is `upperIncompleteGamma a (e^w)`. -/
@[expose]
def upperIncompleteGammaOnLog (a w : ℂ) : ℂ :=
  upperIncompleteGamma a (exp w) - segmentIntegral (fun u => exp (a*u-exp u)) (log (exp w)) w

/-- The lower incomplete Gamma function `γ(a, z) = Γ(a) z^a γ*(a, z)` on the logarithmic plane,
at `z = e^w` with the power `z^a = e^{aw}` (DLMF 8.2.6). At the poles `a = 0, -1, -2, …` it takes
the junk value `0` of Mathlib's `Γ(a)`. -/
@[expose]
def lowerIncompleteGammaOnLog (a w : ℂ) : ℂ :=
  Gamma a*exp (a*w)*tricomiIncompleteGamma a (exp w)

/-- The analytically continued `P(a, z) = z^a γ*(a, z)` (DLMF 8.2.4, 8.2.7), entire in `a`.
Away from nonpositive integral `a` it is the quotient `γ(a,z)/Γ(a)`; at `a = -n` and `z ≠ 0` it
takes the limiting value `1`. The power `z^a` is principal; at `z = 0` it is `0` for `a ≠ 0` and
`1` for `a = 0`. -/
@[expose,
  dlmf 8.2.E4]
def regularizedGamma (a z : ℂ) : ℂ :=
  z^a*tricomiIncompleteGamma a z

/-- The analytically continued `Q(a, z) = 1 - P(a, z)` (DLMF 8.2.4), with `P` the continued
`regularizedGamma` on the principal branch. Away from nonpositive integral `a` it is
`Γ(a, z)/Γ(a)`; at `a = -n` and `z ≠ 0` it takes the limiting value `0`. -/
@[expose,
  dlmf 8.2.E4]
def regularizedIncompleteGammaQ (a z : ℂ) : ℂ :=
  1-regularizedGamma a z

/-- The continued `P(a, z) = z^a γ*(a, z)` on the logarithmic plane, at `z = e^w` with the power
`z^a = e^{aw}`; on the principal sheet it is `regularizedGamma a (e^w)`. -/
@[expose]
def regularizedGammaOnLog (a w : ℂ) : ℂ :=
  exp (a*w)*tricomiIncompleteGamma a (exp w)

/-- The continued `Q(a, z) = 1 - P(a, z)` on the logarithmic plane, at `z = e^w`, with `P` the
function `regularizedGammaOnLog`. -/
@[expose]
def regularizedIncompleteGammaQOnLog (a w : ℂ) : ℂ :=
  1-regularizedGammaOnLog a w

/-- Unfolding lemma for `upperIncompleteGammaOnLog`. -/
theorem upperIncompleteGammaOnLog_def (a w : ℂ) :
    upperIncompleteGammaOnLog a w = upperIncompleteGamma a (exp w) -
      segmentIntegral (fun u => exp (a * u - exp u)) (log (exp w)) w :=
  rfl

/-- Unfolding lemma for `lowerIncompleteGammaOnLog`. -/
theorem lowerIncompleteGammaOnLog_def (a w : ℂ) :
    lowerIncompleteGammaOnLog a w = Gamma a * exp (a * w) * tricomiIncompleteGamma a (exp w) :=
  rfl

/-- Unfolding lemma for `regularizedGamma`: `P(a, z) = z^a γ*(a, z)`. -/
theorem regularizedGamma_def (a z : ℂ) :
    regularizedGamma a z = z ^ a * tricomiIncompleteGamma a z :=
  rfl

/-- Unfolding lemma for `regularizedIncompleteGammaQ`: `Q(a, z) = 1 - P(a, z)`. -/
theorem regularizedIncompleteGammaQ_def (a z : ℂ) :
    regularizedIncompleteGammaQ a z = 1 - regularizedGamma a z :=
  rfl

/-- Unfolding lemma for `regularizedGammaOnLog`. -/
theorem regularizedGammaOnLog_def (a w : ℂ) :
    regularizedGammaOnLog a w = exp (a * w) * tricomiIncompleteGamma a (exp w) :=
  rfl

/-- Unfolding lemma for `regularizedIncompleteGammaQOnLog`. -/
theorem regularizedIncompleteGammaQOnLog_def (a w : ℂ) :
    regularizedIncompleteGammaQOnLog a w = 1 - regularizedGammaOnLog a w :=
  rfl

/-- `P(a,z) + Q(a,z) = 1` for all complex `a` and `z`; stronger than DLMF 8.2.5 as formalized
in `regularizedGamma_add_regularizedIncompleteGammaQ`, which assumes `z ≠ 0` and `a` not a
nonpositive integer. -/
@[dlmf 8.2.E5 "stronger than DLMF: no conditions on a, z"]
theorem regularizedGamma_add_regularizedIncompleteGammaQ' (a z : ℂ) :
    regularizedGamma a z + regularizedIncompleteGammaQ a z = 1 := by
  rw [regularizedIncompleteGammaQ_def]
  ring

/-- `P(a,z) + Q(a,z) = 1` (DLMF 8.2.5) for `z ≠ 0` and `a` not a nonpositive integer. -/
@[dlmf 8.2.E5]
theorem regularizedGamma_add_regularizedIncompleteGammaQ {a : ℂ} (_ha : ∀ k : ℕ, a ≠ -k)
    {z : ℂ} (_hz : z ≠ 0) : regularizedGamma a z + regularizedIncompleteGammaQ a z = 1 :=
  regularizedGamma_add_regularizedIncompleteGammaQ' a z

/-- The two forms of `P` agree at `z = e^w` with `w` the principal logarithm of `z`. -/
theorem regularizedGammaOnLog_log {a z : ℂ} (hz : z ≠ 0) :
    regularizedGammaOnLog a (log z) = regularizedGamma a z := by
  rw [regularizedGammaOnLog_def, regularizedGamma_def, exp_log hz, cpow_def_of_ne_zero hz,
    mul_comm a]

end DLMF.Confluent
