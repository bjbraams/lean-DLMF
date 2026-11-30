/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.Gamma.Basic.BarnesG
public import DLMF.Gamma.Basic.Definitions
public import DLMF.Gamma.Basic.Digamma
public import DLMF.Gamma.Basic.DigammaBridge
public import DLMF.Gamma.Basic.PadicGamma
public import DLMF.Gamma.Basic.RealDigamma
public import DLMF.Gamma.Basic.ScaledGamma

/-!
# Gamma functions: foundational definitions and basic identities

This umbrella collects the Gamma-family API of DLMF Chapter 5: the Weierstrass product,
digamma and polygamma functions, the scaled Gamma function, Barnes G, and the supporting
p-adic Gamma definitions. The complex functions retain their principal logarithms and
stated pole exclusions; totalized special values are recorded by the defining modules.
The imported identities and calculus depend only on foundational libraries.
-/
