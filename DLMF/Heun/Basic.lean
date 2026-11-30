/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.Heun.Basic.Definitions
public import DLMF.Heun.Basic.Equation

/-!
# Heun functions: foundational definitions and equations

The local and continued Heun families use the DLMF Chapter 31 normalization at their
base points. The parameter conventions keep Fuchs's relation explicit when required.
This umbrella exposes the defining differential equations and the foundational API,
including singularity-cleared identities at the points where the totalized statements
remain valid. Branches and continuation data are specified by the definition module.
-/
