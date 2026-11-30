/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.Airy.Integrals.HalfLineLaplace.LaplaceTransforms
public import DLMF.Airy.Integrals.HalfLineLaplace.MellinStieltjesAndTails

/-!
# Airy transforms and repeated integrals

One-sided Laplace transforms of `Ai(t)`, `Ai(-t)` and `Bi(-t)`, the Mellin transform of
`Ai`, the Stieltjes-type representations of `Ai` and `Bi`, and repeated integrals
(DLMF 9.10.14–9.10.22). The Laplace transforms use first-order differential equations.
The Mellin evaluation uses the Bessel K moment and the Gamma multiplication formula.

## Main definitions

* `airyAiLaplace`: `L(p) = ∫₀^∞ e^{-pt} Ai(t) dt`.
* `airyBiNegLaplace`: `∫₀^∞ e^{-qt} Bi(-t) dt`.
* `airyRepeatedTail`: repeated upper improper integrals.

## Main results

* `airyAiLaplace_ode`: the transform equation `L'(p) = -p² L(p) + Ai'(0) + p Ai(0)`.
* `airyAi_laplace`: DLMF 9.10.14.
* `airyAi_negative_laplace`: DLMF 9.10.15.
* `airyBi_negative_laplace`: DLMF 9.10.16.
* `airyAi_mellin`: the Mellin transform of `Ai` (DLMF 9.10.17).
* `airyAi_stieltjes`: DLMF 9.10.18.
* `airyBi_stieltjes_principalValue_converges`: convergence of the principal value in
  DLMF 9.10.19. Its evaluated representation is in `StieltjesBoundary.lean`.
* `airyAi_double_integral`, `airyBi_double_integral`: DLMF 9.10.20, 9.10.21.
* `airyAi_repeated_integrals`: DLMF 9.10.22, from horizontal moments of the two rotated
  Airy functions and the Mellin transform.
-/
