/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.Airy.Basic.Connections
public import DLMF.Airy.Basic.Definitions
public import DLMF.Airy.Basic.Maclaurin
public import DLMF.Airy.Basic.ModulusPhase
public import DLMF.Airy.Basic.Properties
public import DLMF.Airy.Basic.Scorer
public import DLMF.Airy.Basic.Upstream

/-!
# Airy functions: foundational definitions and calculus

The entire functions `airyAi`, `airyBi` and their derivatives use the DLMF normalization
of the Maclaurin series. Their basic API includes Airy's equation, the Wronskian, values
at zero, rotations, parity, conjugation and the bridges to other canonical functions.
The normalized Scorer functions and the real modulus and phase are included with their
stated domains, and `DLMF.Airy.Basic.Upstream` identifies `airyAi`, `airyBi` with
`TauCeti.airyAi`, `TauCeti.airyBi`. This umbrella collects the foundational modules for DLMF
Chapter 9.
-/
