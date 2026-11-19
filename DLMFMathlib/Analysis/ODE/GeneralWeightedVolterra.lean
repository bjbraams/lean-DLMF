/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.WeightedVolterra.Existence
public import DLMFMathlib.Analysis.ODE.WeightedVolterra.SelfForcing

/-!
# Weighted derivative-coupled Volterra equations on oriented paths

Olver, *Asymptotics and Special Functions*, Chapter 6, §10.2 and Theorems 10.1–10.2,
pp. 218–220, synopsis O-6.14–O-6.16. The kernel, iteration, existence and self-forcing
modules retain finite or improper endpoints, finitely many exceptional path points,
actual arc-length weights, compact-uniform Picard convergence and explicit jet bounds.
-/
