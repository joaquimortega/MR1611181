# M08 Necessity: the norm estimate of §2.2

**Status: complete, no `sorry`.**
**Depends on**: M06, M07, `lintegral_average_rpow_le_fst` (M02, `Operators.lean`). **Provides**: `necessity` (pinned, moved verbatim).

## Overview and differences from the paper
The paper decomposes `u = Πu + L[∂∂̄u]`, composes with automorphisms, evaluates at the origin, uses Schur's lemma, and removes the smoothness of `u` by
regularization; this covers `1 < p`. Here the equation is tested with a Möbius invariant cut-off in `z₁`, which gives
for every `z₁ ∈ D` and a.e. `w`

  `θ₁₁(D_{z₁}(ε), w) ≤ C(1-|z₁|²)⁻² ∫_{D_{z₁}(r)} |u(ζ,w)| dm(ζ)`,   (*)

that is, an average of `|u|` over a hyperbolic disc. Averages are bounded on `Lᵖ`, `1 ≤ p < ∞`. The argument is local, valid for `p = 1`, for any locally
integrable `u`, and needs neither regularization nor plurisubharmonicity of `u`.

**Junk values.** If `‖u‖_p = ∞` the right side of `necessity` is `∞` only when `C > 0`. The estimate is proved first for integrals,
`∫ f^p ≤ A∫|u|^p` in `[0,∞]`, with one `A` for all `Θ, u`; the pinned statement follows with `C = A^{1/p}` in all cases
(`A = 0` would force `f = 0` a.e.). `f` is measurable by `measurable_sliceMass`, `u` a.e. measurable by local integrability.

## `Necessity/Cutoff.lean`
`ddbar f = ∂∂̄f` in one variable; `moebius z ζ = (ζ-z)/(1-z̄ζ)`.
* `hasDerivAt_moebius`: `φ_z' = ρ(z)/(1-z̄ζ)²`; `norm_deriv_moebius_le`: `|φ_z'| ≤ 4/ρ(z)`, as `ρ(z) ≤ 2|1-z̄ζ|`.
* `ddbar_comp`: `∂∂̄(S∘φ) = |φ'|²(∂∂̄S)∘φ`, `φ` holomorphic. `conjWirtingerDeriv_comp_eq_conj_smul` gives `∂̄(S∘φ) = φ̄' (∂̄S)∘φ`; then the product rule,
  `∂(φ̄') = 0`, and the chain rule for `∂` (conjugate of the one for `∂̄`).
* **`exists_moebiusCutoff`**: `r₀ = (1+ε)/2`, `r = (1+r₀)/2`, `S` a cut-off, `1` on `|ζ| ≤ ε`, `0` for `|ζ| ≥ r₀`; `χ_z = S∘φ_z` on `D`, `0` elsewhere.
  Support in a compact set by `pdisc_subset_isCompact`; `|∂∂̄χ_z| ≤ 16 sup|∂∂̄S| ρ(z)⁻²`; `∂∂̄χ_z = 0` off `D_z(r)` (`S∘φ_z` vanishes near such points as `r₀ < r`).

## `Necessity.lean`
* `IsSolution.congr_ae`, `IsSolution.swap`: invariance under a.e. modification of `u`, and under the exchange of variables.
* `integral_mul_eq`: `coeff_eq 0 0` tested with `χ(z₁)ψ(z₂)`, `coeff_left` and Fubini (`integral_prod_symm`, `restrict_bidisc`):
  `∫_D ψ(w)∫χ dκ₁(w) dm(w) = ∫_D ψ(w)∫_D u(ζ,w)∂∂̄χ(ζ) dm(ζ)dm(w)`. Integrability on `D×K`: `integrable_mul_ddbar`.
* `ae_integral_eq`: both inner integrals are locally integrable in `w` (`locallyIntegrableOn_integral`: bounded by `M κ₁(w)(discK N)`), so they agree a.e.:
  `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`.
* `exists_measure_pdisc_le`: this is (*): `1_{D_z(ε)} ≤ χ_z`, then the bound of `∂∂̄χ_z`.
* `exists_lintegral_left_le`: replace `u` by a Borel function (`AEMeasurable.mk`), so that both sides of (*) are measurable in `(z₁,w)` and (*) holds a.e. on `D²`
  (`Measure.ae_prod_iff_ae_ae`); then `lintegral_average_rpow_le_fst`.
* `exists_lintegral_sliceMass_le`: the second slice by `IsSlicing.swap`; `(a+b)^p ≤ 2^{p-1}(a^p+b^p)` (`ENNReal.rpow_add_le_mul_rpow_add_rpow`).
* **`necessity`**:
```lean
theorem necessity {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, ∀ (Θ : ClosedPositiveCurrent) (κ₁ κ₂ : Kernel ℂ ℂ), IsSlicing Θ κ₁ κ₂ →
      ∀ u : ℂ × ℂ → ℝ, IsSolution Θ u →
        eLpNorm (sliceMass κ₁ κ₂ ε) (ENNReal.ofReal p) (volume.restrict bidisc) ≤
          ENNReal.ofReal C * eLpNorm u (ENNReal.ofReal p) (volume.restrict bidisc)
```

## NOTEBOOK candidates
* **S, pp. 106-110 (D-04, N-07)**: §2.2 can be replaced by (*). It includes `p = 1`, where the paper refers to [C], [A], and gives a constant depending only on `p`, `ε`.
* The misprints of pp. 106-110 seen here are already N-01, N-02, N-03, N-13, N-14, N-19, N-20.

## Requests
None.
