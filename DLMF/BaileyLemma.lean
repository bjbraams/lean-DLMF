/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.QSeries.BaileyLemma

/-!
# Bailey pairs and the Bailey transform

This entry point re-exports `DLMF.QSeries.BaileyLemma`. The predicate `IsBaileyPair` records the
relation between the two sequences relative to a parameter `a`. The results include `unit_pair`,
the transformation `bailey_lemma` and its limit `bailey_limit_relation`.
-/
