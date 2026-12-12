/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.Coulomb.Basic.RealOrder

public import DLMF.Coulomb.Basic.Functions
public import DLMF.Coulomb.Basic.AuxiliaryData
public import DLMF.Coulomb.Basic.Properties

/-!
# Coulomb functions: foundational definitions

The Coulomb wave functions of DLMF §33.2, the recurrence coefficients of DLMF 33.4.1, the phase
shift with DLMF's branch and the complex-order regular solution of DLMF §33.13, with the
elementary §33.2 properties of the turning point and the normalizing constant
(`DLMF.Coulomb.Basic.Properties`).
-/
