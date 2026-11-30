/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.Mathieu.SecondSolutions.Ince
public import DLMF.Mathieu.SecondSolutions.PeriodicParts
public import DLMF.Mathieu.SecondSolutions.Normalization

/-!
# Second Mathieu solutions: noncoexistence, periodic parts and normalization

The functions `mathieuFe n z q` and `mathieuGe n z q` are the second solutions of
DLMF §28.5 for real `q`, normalized through the factors `mathieuFeC` and `mathieuGeS`.
Their secular parts involve `z ce_n` and `z se_n`; the remaining corrections are periodic.
The index-zero value at `q = 0` retains its defining exceptional normalization.

## Main results

* `mathieu_ince`: noncoexistence of independent periodic solutions for nonzero complex `q`.
* `mathieuFeF_periodicity` and `mathieuGeG_periodicity`: the periodic corrections.
* `mathieuFeC_ne_zero` and `mathieuGeS_ne_zero`: nonzero normalization factors for real `q ≠ 0`.
* `mathieuFeF_unique`, `mathieuGeG_unique`: uniqueness of the normalized corrections.
* `mathieuCe_mathieuFe_wronskian`, `mathieuSe_mathieuGe_wronskian`: DLMF 28.5.8–28.5.9.

The normalization module also gives sign changes in `q`, special values and limits at zero.
-/
