# M12 ZeroVarieties: Corollary 2.3

**Status: complete, no `sorry` of its own**; `corollary23` depends on `sorryAx` only through `theorem21` (M10) and
`exists_isSlicing` (M07), now imported from `Statements.lean`.
**Depends on**: M11, `theorem21`, `exists_isSlicing`. **Provides**: `corollary23` (moved verbatim from `Statements.lean`),
`IsPluriharmonic.exists_re_ae_eq`, `IsSolution.sub`.

## `ZeroVarieties/Weyl.lean`: pluriharmonic distributions
`IsPluriharmonic w`: `w ∈ L¹_loc(D²)` real, `∫ w ∂_j∂̄_kφ = 0` for all `j, k, φ`.
1. `weaklyHarmonicOn`: on the Euclidean `WithLp 2 (ℂ × ℂ)`, `Δ = 4(∂₁∂̄₁+∂₂∂̄₂)` (`laplacian_euc`, orthonormal basis
   `eucBasis`), so `w` is weakly harmonic; `exists_contDiffOn_ae_eq`: `w = v` a.e., `v ∈ C²(D²)`
   (Tau Ceti `WeaklyHarmonicOn.exists_harmonicOnNhd_ae_eq`).
2. `exists_local`: near each point `v` coincides with `V ∈ C_c²(ℂ²)` (cutoff), and integration by parts
   (`integral_mul_dz_eq`, `integral_mul_dzbar_eq`) gives `∂_j∂̄_kV = 0` pointwise (`dz_dzbar_eq_zero_of_integral`).
3. `exists_re_ae_eq`: `ω = 2(∂₁v dz₁ + ∂₂v dz₂)` is `C¹` with symmetric derivative, since `∂̄_k∂_jv = 0` and `∂₁∂₂v = ∂₂∂₁v`
   (`fderiv_eq_of_dzbar_eq_zero`). `Convex.exists_forall_hasFDerivAt_of_fderiv_symmetric` (over `ℂ`) gives `G` with `dG = ω`,
   holomorphic; `d(Re G) = dv`, so `Re G - v` is constant on the convex set `D²`.

## `ZeroVarieties.lean`
* `exists_sameZeros_of_isSolution`: `i∂∂̄u = i∂∂̄log|h|` ⟹ `u - log|h| = Re G` a.e.; `f = e^G h` has `log|f| = u` a.e. (where `h ≠ 0`;
  at zeros `log 0 = 0`, a null set by `ae_ne_zero`).
* `lintegral_sliceMass_logCurrent_lt_top_iff`: `∫ sliceMass^p = ofReal(π/2)^p ∫ crossCount^p`, by `sliceMass_ae_eq`,
  `lintegral_congr_ae`, `lintegral_const_mul'` (finite constant, no measurability of `crossCount`).
* `corollary23`: with `κ` from `exists_isSlicing (logCurrent h hh h0)` and `theorem21`. (⟹) `log|f|` solves the equation for the
  same current (`isSolution_log_norm_of_sameZeros`). (⟸) the previous item.

## Requests
At integration replace `public import ZeroSetsBidisk.Statements` in `ZeroVarieties.lean` by the modules of `exists_isSlicing`
(M07) and `theorem21` (M10). Nothing else changes.

## NOTEBOOK candidates
* p. 105, proof of Corollary 2.3 ("in fact a reformulation of Theorem 2.1"): the step from a solution `u ∈ Lᵖ` to `f` is omitted:
  `u - log|h|` is pluriharmonic, hence `Re G`, and `f = h e^G`. Correct; now supplied.
* p. 105, "the analytic variety `V`": the statement needs `V` with multiplicities (an effective divisor), and that every such `V` in
  `D²` is the divisor of some holomorphic `h` (Cousin II, true on the bidisc). The formal statement starts from `h ≢ 0`.
* p. 105, `n_V(z)`: `crossCount` counts the centre `z` of the cross `C_z` twice, once in each arm, as (1) does. The paper's count of
  points of the union `C_z` differs only if `z ∈ V`, a null set of `z`. Moreover `n_V(z) = ∞` when `V` contains
  an arm of `C_z` (e.g. `h = z₂`, `z₂ = 0`), again a null set.
