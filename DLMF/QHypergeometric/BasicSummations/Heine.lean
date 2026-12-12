/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.QHypergeometric.BasicSummations.Heine.Transformations
public import DLMF.QHypergeometric.BasicSummations.Heine.ContiguousAndIntegralRelations

/-!
# Heine's transformations and related two-phi-one identities (DLMF 17.6.5–17.6.29)

The q-analogues of Kummer's theorem, Heine's three transformations, Fine's expansions,
nonterminating and mixed-base sums, connection and contiguous relations, the q-differential
equation, and the Jackson-integral and Mellin–Barnes representations of `₂φ₁`. Cancelled
product forms retain exceptional upper parameters whenever the left series is regular.

## Main results

* `qPochhammerInf_mul_qPochhammerInf_neg`: `(x;q)_∞ (-x;q)_∞ = (x²;q²)_∞`.
* `q_bailey_daum`: 17.6.5.
* `heine_first`, `heine_second`, `heine_third`: 17.6.6–17.6.8.
* `qPochhammerInf_split_sq`: `(a;q)_∞ = (a;q²)_∞ (aq;q²)_∞`.
* `heine_contiguous_c_div_q_sub` … `heine_contiguous_three_term_c`: the contiguous relations
  17.6.17–17.6.24.
* `heine_weighted_qDerivative`: 17.6.26.
* `exists_norm_inv_qPochhammer_self_le`: `1/(q;q)_n` is bounded for `|q| < 1`.
* `heine_qDifferentialEquation`: 17.6.27.
* `heine_jackson_integral`, `heine_mellin_barnes`: 17.6.28 and 17.6.29.

## Submodules

* `DLMF.QHypergeometric.BasicSummations.Heine.Transformations`.
* `DLMF.QHypergeometric.BasicSummations.Heine.ContiguousAndIntegralRelations`.
-/
