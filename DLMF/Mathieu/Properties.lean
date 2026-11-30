/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.Mathieu.Properties.BasicSolutions
public import DLMF.Mathieu.Properties.Floquet
public import DLMF.Mathieu.Properties.FloquetExponents
public import DLMF.Mathieu.Properties.Spectra
public import DLMF.Mathieu.Properties.Eigenfunctions

/-!
# Basic properties of Mathieu's equation and its solutions

Umbrella module for DLMF §28.2: the algebraic forms and symmetries of Mathieu's equation, the
basic solutions `w_I`, `w_II`, Floquet theory and characteristic exponents, the eigenvalues
`a_n(q)`, `b_n(q)` (Table 28.2.1) and the eigenfunctions `ce_n`, `se_n` (Table 28.2.2). The
algebraic forms, symmetries, Wronskian and half-period relations of the basic solutions are in
the foundational module `DLMF.Mathieu.Basic.Properties`; `Properties.BasicSolutions` adds their
joint analyticity in `(z, a, q)`.
-/
