/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Confluent.Basic.KummerM
public import Mathlib.Analysis.Complex.IntegerCompl

/-!
# Tricomi's function `U`

This file defines Tricomi's confluent hypergeometric function `U(a,b,z)` on the principal
branch through the connection formula DLMF 13.2.42.

## Main definitions

* `kummerUConnection`: the connection formula in terms of Kummer's `M`, valid at noninteger `b`.
* `kummerU`: Tricomi's function; at integer `b` it is the limit of the connection formula along
  noninteger parameters.
* `kummerUConnectionOnLog`: the connection formula on the logarithmic argument plane, with `w` a
  logarithm of the argument.

## Main results

* `kummerU_eq_connection`: `kummerU` agrees with the connection formula at noninteger `b`.

## Implementation notes

At integer `b` the totalized Gamma factors in the connection formula do not give the continued
value, so `kummerU` uses `limUnder` there. The definition alone does not establish that the
limit exists; that is `tendsto_kummerUConnection` in `DLMF.Confluent.BasicProperties.Continuity`.
-/

public noncomputable section

open Complex Filter Set Polynomial
open scoped Real Nat Topology ENNReal Interval
open DLMF.Hypergeometric

namespace DLMF.Confluent

/-- The connection formula `Γ(1-b)/Γ(a-b+1) M(a,b,z) + Γ(b-1)/Γ(a) z^{1-b} M(a-b+1,2-b,z)` for
Tricomi's function at noninteger `b` (DLMF 13.2.42), with the principal power. At integer `b`
the totalized Gamma factors do not give the continued value. -/
@[expose]
def kummerUConnection (a b z : ℂ) : ℂ :=
  Gamma (1 - b) / Gamma (a - b + 1) * kummerM a b z +
    Gamma (b - 1) / Gamma a * z ^ (1 - b) * kummerM (a - b + 1) (2 - b) z

/-- The defining formula of `kummerUConnection`. -/
theorem kummerUConnection_def (a b z : ℂ) :
    kummerUConnection a b z =
      Gamma (1 - b) / Gamma (a - b + 1) * kummerM a b z +
        Gamma (b - 1) / Gamma a * z ^ (1 - b) * kummerM (a - b + 1) (2 - b) z := rfl

/-- Tricomi's confluent hypergeometric function `U(a,b,z)` on the principal branch
`|ph z| < π` (DLMF 13.2.42), for all complex `a`, `b`: at noninteger `b` it is the connection
formula `Γ(1-b)/Γ(a-b+1) M(a,b,z) + Γ(b-1)/Γ(a) z^{1-b} M(a-b+1,2-b,z)`
(`kummerU_eq_connection`), and at integer `b` it is the limit of that formula as the second
parameter tends to `b` through nonintegers (`kummerU_of_int`). The definition does not assert
that this limit exists; where it does not, `limUnder` gives an unspecified junk value, so the
integer case needs a `Tendsto` theorem. -/
@[expose,
  dlmf 13.2.E42]
def kummerU (a b z : ℂ) : ℂ := by
  classical
  exact if ∀ k : ℤ, b ≠ k then kummerUConnection a b z else
    Filter.limUnder (𝓝[integerComplement] b) (fun c => kummerUConnection a c z)

/-- The noninteger connection formula on the logarithmic argument plane.
The variable `w` represents a logarithm of the actual argument `exp w`. -/
@[expose]
def kummerUConnectionOnLog (a b w : ℂ) : ℂ :=
  Gamma (1 - b) / Gamma (a - b + 1) * kummerM a b (exp w) +
    Gamma (b - 1) / Gamma a * exp ((1 - b) * w) *
      kummerM (a - b + 1) (2 - b) (exp w)

/-- The complete logarithmic connection expression. DLMF 13.2.42. -/
theorem kummerUConnectionOnLog_def (a b w : ℂ) :
    kummerUConnectionOnLog a b w =
      Gamma (1 - b) / Gamma (a - b + 1) * kummerM a b (exp w) +
        Gamma (b - 1) / Gamma a * exp ((1 - b) * w) *
          kummerM (a - b + 1) (2 - b) (exp w) := rfl

/-- At second parameter one the raw totalized connection expression is zero.
It therefore does not define the continued Tricomi function at that parameter.
DLMF 13.2.42 is a noninteger-parameter formula. -/
@[simp] theorem kummerUConnectionOnLog_one (a w : ℂ) :
    kummerUConnectionOnLog a 1 w = 0 := by
  simp [kummerUConnectionOnLog]

/-- Tricomi's function agrees with its connection formula at noninteger parameters. -/
theorem kummerU_eq_connection (a b z : ℂ) (hb : ∀ k : ℤ, b ≠ k) :
    kummerU a b z = kummerUConnection a b z := by
  simp [kummerU, hb]

/-- At an integer second parameter `b = k`, Tricomi's function is the limit of the connection
formula along noninteger parameters (this is the definition; existence of the limit is a separate
theorem). -/
theorem kummerU_of_int (a z : ℂ) (k : ℤ) :
    kummerU a k z = limUnder (𝓝[integerComplement] (k : ℂ)) (fun c => kummerUConnection a c z) := by
  simp [kummerU]

/-- Compatibility spelling for the noninteger logarithmic connection expression. -/
@[deprecated kummerUConnectionOnLog (since := "2026-11-14")]
noncomputable abbrev kummerUOnLog (a b w : ℂ) : ℂ := kummerUConnectionOnLog a b w

end DLMF.Confluent
