# M10 MainTheorem

File: `ZeroSetsBidisk/MainTheorem.lean`. Depends on M08 (`necessity`), M09 (`sufficiency`, `measurable_sliceMass`,
`lintegral_sliceMass_lt_top_iff`). Provides the pinned `theorem21`, `theorem24`. Both proofs are written in Lean.

**`theorem21`** (p. 104). Let `f = sliceMass κ₁ κ₂ ε`, which is measurable. For `1 ≤ p < ∞`,
`‖f‖_p < ∞ ⇔ ∫fᵖ < ∞` (`eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top`).
(⇒) `necessity`: `‖f‖_p ≤ C‖u‖_p < ∞`. (⇐) `sufficiency`: a solution with `‖u‖_p ≤ C‖f‖_p < ∞`.

**`theorem24`** (p. 105). `theorem21` with `p = 1`, `ε = 1/2`, and `lintegral_sliceMass_lt_top_iff` (M09, §3), which is the
computation of p. 105, `∫θ₁₁(D_{z₁},z₂) = ∫|D_{ζ₁}|θ₁₁ ≃ ∫(1-|ζ₁|²)²θ₁₁`. The paper quotes this theorem from
[C] and [A]; here it is proved.

**`blaschke_iff_condition_one`** (p. 105, remark after Theorem 2.4): for `p = 1` condition (1) and the weighted
Blaschke condition are equivalent; it is `lintegral_sliceMass_lt_top_iff`.

NOTEBOOK candidates: none new. The paper excludes `p = 1` from its proof; the weighted kernels cover it (N-07, D-03).

`ZeroVarieties.lean` (Corollary 2.3) imports this file.
No open requests.
