/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Shifted factorials, Jackson integrals and `q`-gamma

## Main definitions

* `qPochhammer`: the finite `q`-Pochhammer symbol `(a;q)_n` (DLMF 17.2.1).
* `qPochhammerInf`: the infinite `q`-Pochhammer symbol `(a;q)_∞` (DLMF 17.2.4).
* `jacksonIntegral`: Jackson's `q`-integral `∫₀^a f(t) d_q t` (DLMF 17.2.46, AAR §10.1).
* `qGamma`: the `q`-gamma function `Γ_q(x) = (q;q)_∞/(q^x;q)_∞ · (1-q)^{1-x}`
  (DLMF 5.18.4, AAR §10.3).
-/

public noncomputable section

open Complex Finset Filter
open scoped Real Topology

namespace DLMF.QSeries

/-- The finite `q`-Pochhammer symbol `(a;q)_n = ∏_{k<n} (1 - a q^k)` (DLMF 17.2.1), for all
complex `a` and `q`; `(a;q)_0 = 1`. -/
@[expose,
  dlmf 17.2.E1]
def qPochhammer (a q : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => qPochhammer a q n * (1 - a * q ^ n)

/-- The infinite `q`-Pochhammer symbol `(a;q)_∞ = ∏_{k ≥ 0} (1 - a q^k)` (DLMF 17.2.4), as an
unconditional infinite product. For `|q| < 1` the product converges; where it is not
multipliable, `tprod` gives the value `1`. -/
@[expose,
  dlmf 17.2.E4]
def qPochhammerInf (a q : ℂ) : ℂ :=
  ∏' k : ℕ, (1 - a * q ^ k)

/-- The defining formula of `qPochhammerInf`. -/
theorem qPochhammerInf_def (a q : ℂ) :
    qPochhammerInf a q = ∏' k : ℕ, (1 - a * q ^ k) := rfl

/-- Jackson's `q`-integral `∫_0^a f(t)\,d_q t` (AAR §10.1). -/
@[expose,
  dlmf 17.2.E46]
def jacksonIntegral (q a : ℂ) (f : ℂ → ℂ) : ℂ :=
  a * (1 - q) * ∑' n : ℕ, f (a * q ^ n) * q ^ n

/-- The defining formula of `jacksonIntegral`. -/
theorem jacksonIntegral_def (q a : ℂ) (f : ℂ → ℂ) :
    jacksonIntegral q a f = a * (1 - q) * ∑' n : ℕ, f (a * q ^ n) * q ^ n := rfl

/-- The `q`-gamma function `Γ_q(x) = (q;q)_∞ / (q^x;q)_∞ · (1-q)^{1-x}` (DLMF 5.18.4, AAR §10.3),
with principal powers `q^x` and `(1-q)^{1-x}`; the intended range is `0 < q < 1`. At poles
(`q^x ∈ q^{-ℕ}`) the denominator vanishes and the value is the junk `x / 0 = 0`. -/
@[expose,
  dlmf 5.18.E4]
def qGamma (q x : ℂ) : ℂ :=
  qPochhammerInf q q / qPochhammerInf (q ^ x) q * (1 - q) ^ (1 - x)

/-- The defining formula of `qGamma`. -/
theorem qGamma_def (q x : ℂ) :
    qGamma q x = qPochhammerInf q q / qPochhammerInf (q ^ x) q * (1 - q) ^ (1 - x) := rfl

end DLMF.QSeries
