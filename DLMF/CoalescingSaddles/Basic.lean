/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.CoalescingSaddles.Basic.CanonicalIntegrals
public import DLMF.CoalescingSaddles.Basic.ContoursAndSymmetries

/-!
# Canonical integrals and defining data for coalescing saddles

Foundational definitions for DLMF Chapter 36: the potentials, contours and canonical integrals
with the catastrophe, bifurcation and Stokes sets and the scaling indices
(§§36.2, 36.4–36.6, `Basic.CanonicalIntegrals`), and the integrability, elementary special
values and symmetries of the canonical integrals (§36.2, `Basic.ContoursAndSymmetries`). The
auxiliary data of the theorem layer (moments, series coefficients, approximate zero loci and the
stationary-phase sum of §§36.7–36.11) are in `DLMF.CoalescingSaddles.AuxiliaryData`, and the
parametrizations of the Stokes sets (§36.5) in `DLMF.CoalescingSaddles.StokesSets`.
-/
