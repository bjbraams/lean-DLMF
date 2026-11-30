/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.Core.Upstream
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Addition

/-!
# DLMF Chapter 22 and Mathlib

Pointers from DLMF Chapter 22 to upstream declarations. Mathlib has no Jacobian elliptic
functions; it supplies the two-variable theta function `jacobiTheta₂`, from which the project's
`θ₁, …, θ₄` and hence all twelve Jacobian functions of `DLMF.JacobiElliptic.Basic` are built.
TauCeti has the real-variable `am, sn, cn, dn` for a real modulus `k` with `k² < 1`
(`TauCeti.Analysis.SpecialFunctions.JacobiElliptic`), their addition theorems and their `k → 1`
degenerations; the complex theta-quotient functions agree with them on the real line
(`jacobiSn_ofReal_eq_tauCeti` and its companions). Neither library has the complete elliptic
integral of complex modulus or the Landen and cyclic identities. The limiting forms of
Tables 22.5.3–22.5.4 have Mathlib's elementary functions as their targets.
-/

-- DLMF 22.2.4–22.2.11: the theta quotients are built from Mathlib's `jacobiTheta₂`.
dlmf_upstream 22.2.E11 jacobiTheta₂
  "partial: ingredient only; jacobiTheta₂ z τ = θ₃(πz | τ), from which θ₁…θ₄ and the twelve \
  Jacobian functions are defined locally"

-- Tables 22.5.3–22.5.4: limiting values are Mathlib's trigonometric and hyperbolic functions.
dlmf_upstream 22.5.T3 Complex.sin "partial: target of sn, sd as k → 0"
dlmf_upstream 22.5.T4 Complex.tanh "partial: target of sn as k → 1"

-- DLMF 22.16.1 and 22.2.4–22.2.6 on the real line: TauCeti's real amplitude and `sn, cn, dn`.
dlmf_upstream 22.16.E1 TauCeti.Real.jacobiAm
  "different convention: real argument and modulus with k² < 1, modulus first, defined as the \
  inverse of TauCeti.Real.legendreF; bridge \
  DLMF.JacobiElliptic.Real.jacobiAmOfParameter_sq_eq_jacobiAm"
dlmf_upstream 22.2.E4 TauCeti.Real.jacobiSn
  "different convention: real argument, real modulus with k² < 1, defined through the amplitude; \
  bridge DLMF.JacobiElliptic.jacobiSn_ofReal_eq_tauCeti for 0 < k < 1"
dlmf_upstream 22.2.E5 TauCeti.Real.jacobiCn
  "different convention: real argument, real modulus with k² < 1, defined through the amplitude; \
  bridge DLMF.JacobiElliptic.jacobiCn_ofReal_eq_tauCeti for 0 < k < 1"
dlmf_upstream 22.2.E6 TauCeti.Real.jacobiDn
  "different convention: real argument, real modulus with k² < 1, defined through the amplitude; \
  bridge DLMF.JacobiElliptic.jacobiDn_ofReal_eq_tauCeti for 0 < k < 1"

-- DLMF 22.8.1–22.8.3: the addition theorems on the real line.
dlmf_upstream 22.8.E1 TauCeti.Real.jacobiSn_add "special case: real arguments, real k with k² < 1"
dlmf_upstream 22.8.E2 TauCeti.Real.jacobiCn_add "special case: real arguments, real k with k² < 1"
dlmf_upstream 22.8.E3 TauCeti.Real.jacobiDn_add "special case: real arguments, real k with k² < 1"
