/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.Confluent.ZeroTools.SturmComparison
public import DLMF.Confluent.ZeroTools.TricomiCounts

/-!
# Zero counts of Tricomi's `U` by Sturm comparison

Tools for the real zero counts of DLMF §13.9(ii). For real parameters `a`, `b` and `x > 0`,
`U(a,b,x)` is real (`KummerUZeroCount.realU_im`, `KummerUZeroCount.realU_eq`) and satisfies the
self-adjoint form `(x^b e^{-x} y')' - a x^{b-1} e^{-x} y = 0` of Kummer's equation on `(0, ∞)`
(`KummerUZeroCount.realU_isSol`).

## Main definitions

* `IsSturmTypeSolutionIoi`: `y`, with derivative `y'`, solves `(p y')' + q y = 0` on `(0, ∞)`.
* `KummerUZeroCount.realU`, `KummerUZeroCount.derivRealU`: `U(a,b,·)` and its derivative on the
  positive real axis, as real functions.
* `KummerUZeroCount.selfAdjointCoeff`: the coefficient `q(x) = -a x^{b-1} e^{-x}` of the
  self-adjoint form.

## Main results

* `KummerUZeroCount.between`: Sturm comparison between consecutive zeros.
* `KummerUZeroCount.upper_right`, `KummerUZeroCount.lower_right`, `KummerUZeroCount.lower_left`,
  `KummerUZeroCount.lower_whole`: comparisons at the ends of the half-line and on the whole
  half-line.
* `KummerUZeroCount.lower_count`, `KummerUZeroCount.upper_count`: lower and upper zero counts from
  exactly known comparison functions.
* `KummerUZeroCount.realU_simple`: for `a ∉ -ℕ` the zeros of `U(a,b,·)` on `(0, ∞)` are simple.
* `KummerUZeroCount.realU_asymp`: `U(a,b,x) x^a → 1` as `x → ∞` (DLMF 13.2.6), for real parameters.
* `KummerUZeroCount.realU_posZeros_count`: for `b ≥ 1` and `a < 0` nonintegral, `U(a,b,·)` has
  exactly `⌈-a⌉` positive zeros.
* `KummerUZeroCount.connection_neg`, `KummerUZeroCount.wronskian_neg`: the connection formula
  13.2.41 and the Wronskian 13.2.34 on the negative real axis.
* `KummerUZeroCount.realU_neg_ne_zero`: for real `a ∉ -ℕ` and real `b ≤ a + 1`, the principal branch
  of `U` has no zeros on the negative axis (DLMF 13.9.13 in pointwise form).

## Implementation notes

The comparison theory is that of `DLMF/Legendre/ZeroTools.lean` (namespace
`DLMF.Legendre.LegendreSturm`), transplanted from `(-1, 1)` to `(0, ∞)` with a general positive
weight `p`: for two solutions `y`, `u` of `(p y')' + q y = 0` with coefficients `qy < qu`, the
weighted Wronskian `W = p (u'y - uy')` is strictly monotone wherever `u y > 0`. At the ends, a sign
of `W` forces `y/u` to diverge as soon as `p u² = O(x)` at `0` or `p u² = O(1)` at `∞`.

The comparison functions are the polynomial cases `U(-n,b,x) = (-1)ⁿ n! L_n^{(b-1)}(x)`
(DLMF 13.6.19), whose zeros are those of the Laguerre polynomial (`laguerrePolynomialL_zeros_pos`,
DLMF 18.16(iv)). Simplicity of zeros comes from the Wronskian 13.2.34. The positive-zero count
gives DLMF 13.9.14 by Kummer's transformation.

The helpers live in the namespace `KummerUZeroCount`.

## Submodules

* `DLMF.Confluent.ZeroTools.SturmComparison`.
* `DLMF.Confluent.ZeroTools.TricomiCounts`.
-/
