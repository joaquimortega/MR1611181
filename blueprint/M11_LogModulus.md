# M11 LogModulus: the current `i∂∂̄ log|h|` and its slices

**Status: complete, no `sorry`** (axioms `propext, Classical.choice, Quot.sound`).
**Depends on**: `Defs` only, plus Mathlib and Tau Ceti (not on M06/M07: `IsSlicing` is a definition of `Defs`).
**Provides** (contract): `logCurrent h hh h0`, `isSolution_logCurrent`, `ae_slice_eq`; also `isSolution_log_norm_of_sameZeros`,
`sliceMass_ae_eq`, `ae_ne_zero`, `locallyIntegrableOn_log_norm_bidisc`, `integrable_mul_test`, `setIntegral_mul_test`, `currentOf`,
`exists_countable_separating`, `dz_comm`, `dzbar_comm`, `dz_comm_dzbar`.

Hypotheses throughout: `hh : DifferentiableOn ℂ h bidisc`, `h0 : ∃ z ∈ bidisc, h z ≠ 0`. `L = log‖h‖` (`Real.log 0 = 0`).

## Differences from the paper and from README §2
The paper quotes Lelong–Poincaré (p. 105). README proposed `½log(|h|²+δ)`, `δ → 0`, for positivity. This is replaced by one formula,
from which positivity, the slices and the invariance under `h ↦ gh` all follow: for `c ∈ ℂ`, `ξ = (1,c)`, `φ` a test function,

  (LP_c)  ∫ L · Σ ξ_j ξ̄_k ∂_j∂̄_k φ = ∫_w (π/2) Σ_a ord_a(h(·, w+c·)) φ(a, w+ca) dm(w).

No regularization, no several-variable Weierstrass theory, no Osgood lemma (only one-variable identity theorems).

## Files and proofs
**`LogModulus/OneVariable.lean`** (`g` holomorphic on an open `U`, `analyticOrderAt g z ≠ ⊤` on `U`).
* `exists_log_norm_ae_eq`: near a compact `K ⊆ U`, `log|g| = Σ_{u∈F} ord_u log|z-u| + log|G|` a.e. (`MeromorphicOn.extract_zeros_poles`,
  `…_log`, on a compact `K'` with `K ⊆ int K'`). Adapted from MR1612330 `Zeros/LogModulus.lean` (provenance line in the file).
* `locallyIntegrableOn_log_norm`; `log_norm_le_integral_closedBall`: `πr² log|g(c)| ≤ ∫_{D(c,r)} log|g|` (Tau Ceti: Jensen's
  `log_norm_le_circleAverage_log_norm` and polar coordinates `integral_annulus_eq_integral_circleMap`).
* `lintegral_abs_log_norm_le`: `|g| ≤ M`, `M ≥ 1`, `g(c) ≠ 0` ⟹ `∫_{D(c,r)} |log|g|| ≤ πr²(2 log M - log|g(c)|)`, since
  `|t| ≤ 2 log M - t` for `t ≤ log M`.
* `integral_log_norm_mul_laplacian_eq` (real `χ`) and `…_complex`: `∫ log|g| Δχ = 2π Σᶠ_a ord_a(g) χ(a)`
  (Tau Ceti `integral_laplacian_mul_planarNewtonianKernel_sub`; `log|G|` is harmonic).

**`LogModulus/Lines.lean`**: `hess φ z` = second derivative; commutation of `dz j`, `dzbar k` on `C²` functions;
`levi c φ = Σ ξ_jξ̄_k ∂_j∂̄_kφ`, and `levi_eq_laplacian_line : levi c φ (l, w+c*l) = Δ(s ↦ φ(s,w+cs)) l / 4`.

**`LogModulus/Basic.lean`**
* `exists_ne_zero_near`: if `h = 0` on `ball a r`, then `h(·,y) = 0` on `D` for `y` near `a₂`, then `h(x,·) = 0` on `D` for all `x`.
* `ae_order_fst_ne_top`, `ae_ne_zero`: with `h(q) ≠ 0`, `h(q₁,·)` vanishes only on a null set; for the other `z₂` the slice
  `h(·,z₂)` is not identically zero. **This is where the slices that vanish identically are discarded.**
* `integrableOn_log_norm_closedBall`: on a polydisc centred at `p`, `h(p) ≠ 0`: the one-variable estimate in `z₁`, then
  `log|h(p₁,·)| ∈ L¹`. `locallyIntegrableOn_log_norm_bidisc` follows with `p` close to the given point.

**`LogModulus/Levi.lean`**: the shear `(λ,w) ↦ (λ,w+cλ)` preserves the measure; `ae_order_line_ne_top` (for a.e. `w`, no zero of
infinite order of `λ ↦ h(λ,w+cλ)`: otherwise `h = 0` on a set of positive measure); `integral_log_norm_mul_levi` is (LP_c);
`…_nonneg`; `integral_log_norm_mul_levi_congr`: the left side of (LP_c) is the same for `f` and `h` if `SameZeros f h`, as the
orders along lines agree (`analyticOrderAt_mul`).

**`LogModulus/Current.lean`**: `ddbarFunctional hu j k φ = ∫_{D²} u ∂_j∂̄_kφ`. Linear algebra: `nonneg_of_forall_line`
(positivity for `ξ = (1,c)` gives all `ξ`: homogeneity if `ξ₀ ≠ 0`, continuity if `ξ₀ = 0`) and `eq_of_forall_line` (`c = 0, ±1, i`
determine the four coefficients). `currentOf`, `logCurrent`, `isSolution_logCurrent`, `isSolution_log_norm_of_sameZeros`.

**`LogModulus/Separation.lean`**: `exists_countable_separating`: a countable set of nonnegative `C_c^∞(D)` functions that separates
the measures carried by `D` and finite on compacts (`1-(1-f)ⁿ ↑ 1_U`, `supp f = U`, `U` in a countable π-system). Usable in M07
for `IsSlicing.ae_eq`.

**`LogModulus.lean`**
* `zeroMeasure g = (π/2) Σ_{a∈D} ord_a(g) δ_a`; `zeroMeasure_apply`: `= ofReal (π/2) * zeroCount g S` for measurable `S ⊆ D`.
* `ae_integral_slice_eq`: for fixed `χ`, testing with `χ(z₁)ψ(z₂)`, all `ψ`: `∫χ dκ₁(z₂) = ¼∫ log|h(·,z₂)| Δχ` for a.e. `z₂`
  (both sides in `L¹_loc(D)`; `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`). No measurability of `zeroCount` is used.
* `ae_slice_eq` (stronger than the contract; equality of measures, any `Θ` solved by `log|h|`):
```lean
theorem ae_slice_eq … (hΘ : IsSolution Θ fun z ↦ Real.log ‖h z‖) (hκ : IsSlicing Θ κ₁ κ₂) :
    (∀ᵐ w ∂(volume.restrict disc), κ₁ w = zeroMeasure fun s ↦ h (s, w)) ∧
      ∀ᵐ w ∂(volume.restrict disc), κ₂ w = zeroMeasure fun s ↦ h (w, s)
```
  The second half is the first applied to `h ∘ Prod.swap`.
* `sliceMass_ae_eq`: `sliceMass κ₁ κ₂ ε = ofReal (π/2) * crossCount h ε` a.e. on `D²`.

## Requests
None. At integration, some helpers duplicate other modules under different names (`isOpen_unitDisc`, `mem_bidisc_iff_disc`,
`dz_comm_dzbar`, `dz_eq_comb`, `dzbar_eq_comb`); the coordinator may merge them.

## NOTEBOOK candidates
* p. 104, `θ₁₁ = Δ_{z₁}u`: with `Θ = i∂∂̄u` and `Θ = i Σ θ_ij dz_i ∧ dz̄_j`, `θ₁₁ = ∂₁∂̄₁u = ¼Δ_{z₁}u`. A constant; harmless.
* p. 104, "`θ₁₁(z₁,z₂)` is a positive measure in the first variable, if we fix `z₂`": true only for almost every `z₂`. For
  `u = log|z₂|` and `z₂ = 0` the slice of `u` is `≡ -∞`. The argument "because `θ₁₁ = Δ_{z₁}u`" needs `u(·,z₂) ≢ -∞`.
