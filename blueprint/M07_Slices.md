# M07 Slices: existence and uniqueness of the slices

**Status: complete, no `sorry`.**
**Depends on**: M06, M01 (`Disc.lean`), Tau Ceti `cauchyTransform`. **Provides**: `exists_isSlicing`, `IsSlicing.ae_eq` (pinned, moved verbatim),
`IsSlicing.lintegral_left`, `lintegral_right`, `IsSlicing.swap`, `IsSliceKernel.measurable_pdisc`, `IsSlicing.measurable_sliceMass`.

## Overview
`θ₁₁(·,z₂)` is constructed by disintegration of the measure `θ₁₁` over `dm(z₂)`. This requires that the second marginal of `θ₁₁` be absolutely
continuous, which is where `dΘ = 0` enters (it fails for a general positive measure). The proof uses only the first order equation
`∂̄₂θ₁₁ = ∂̄₁θ₁₂` and the one variable Cauchy transform; no potential `u` and no Newtonian kernel are needed.

## `Slices/AbsolutelyContinuous.lean`: `θ₁₁(D × N) = 0` if `m(N) = 0`
* `exists_norm_cauchyTransform_le`: `|g| ≤ 1`, `g = 0` off `S ⊆ D̄` ⟹ `|Pg| ≤ C m(S)^{1/3}` on `D̄` (Hölder, `p = 3`, `q = 3/2 < 2`;
  `TauCeti.norm_cauchyTransform_le`).
* `IsDensity.integral_mul_eq_cauchyTransform`: with `∂̄Pg = g` and `χ₂ = 1` on `supp g`, test `∂̄₂θ₁₁ = ∂̄₁θ₁₂` with `χ₁(z₁)χ₂(z₂)Pg(z₂)`:
  `∫χ₁ g dθ₁₁ = ∫ ∂̄χ₁ χ₂ Pg dθ₁₂ - ∫ χ₁ ∂̄χ₂ Pg dθ₁₁`.
* `exists_integral_le`: hence `|∫χ₁(z₁)g(z₂)dθ₁₁| ≤ A sup_{D̄}|Pg|`, `A` independent of `g`.
* `measure_prod_le`, `measure_prod_eq_zero_of_isCompact`: `N` compact and null, `g = 1` on `N`, supported in its `r`-neighbourhood `N_r`:
  `θ₁₁(K×N) ≤ A C m(N_r)^{1/3} → 0` (`tendsto_measure_cthickening`).
* `measure_univ_prod_eq_zero`: general null `N`, by inner regularity of a finite measure (`MeasurableSet.measure_eq_iSup_isCompact`) and exhaustion.

## `Slices/Kernel.lean`: disintegration
* `discK n = {|ζ| ≤ 1 - 1/(n+1)}`, exhaustion lemmas.
* `exists_weight`: a positive weight `f` with `f μ` finite. `exists_isSliceKernel`: `μ` on `D²`, finite on compacts, second marginal `≪ dm`
  ⟹ `∃ κ, IsSliceKernel κ` and `μ` = image under the swap of `dm|_D ⊗ κ`. Proof: `condKernel` of the finite measure `f μ`, times the density `r(w)` of the
  marginal, times `f⁻¹` (on `D²`). **Every `w`**: `IsSliceKernel` asks for finiteness on compacts for all `w`; `κ_w := 0` where `r(w) = ∞` (a null set) or `w ∉ D`. For the other `w`,
  `κ_w(K) ≤ r(w)/a < ∞`, where `a > 0` is a lower bound of `f` on `discK n × discK n`, `K ⊆ discK n`, `w ∈ discK n`.
* `IsSliceKernel.ae_eq_of_compProd_eq`: uniqueness a.e. (truncate to `discK n`, `Kernel.ae_eq_of_compProd_eq` for finite kernels, countable union).
* `compProd_eq_of_forall_testFunction`: from the defining identity on test functions to an identity of measures.

## `Slices.lean`
```lean
theorem exists_isSlicing (Θ : ClosedPositiveCurrent) : ∃ κ₁ κ₂ : Kernel ℂ ℂ, IsSlicing Θ κ₁ κ₂
theorem IsSlicing.ae_eq …  -- pinned
theorem lintegral_left (h : IsSlicing Θ κ₁ κ₂) (hd : IsDensity Θ σ H) {F : ℂ × ℂ → ℝ≥0∞} …
```
* `exists_isSlicing`: `exists_isSliceKernel_left` for `Θ` and for `Θ.swap`. `IsSlicing.ae_eq`: `compProd_left` for both, then uniqueness.
* `lintegral_left/right`: `∫_D∫ F(ζ,w) dκ₁(w)(ζ) dm(w) = ∫ F ‖H₁₁‖ dσ`, `F ≥ 0` measurable.
* `measurable_pdisc`: `z ↦ κ_{z₂}(D_{z₁}(ε))` is measurable (`Kernel.measurable_kernel_prodMk_left`), hence `measurable_sliceMass`. This is needed because
  `eLpNorm f = ∞` for `f` not a.e. strongly measurable.

## NOTEBOOK candidates
* **G, p. 104 (N-09)**: "a positive measure in the first variable, if we fix `z₂`" holds for a.e. `z₂`, and rests on `θ₁₁(D×N) = 0` for `m(N) = 0`. For D-02: this follows from
  `∂̄₂θ₁₁ = ∂̄₁θ₁₂` and the bound `|Pg| ≤ C m(S)^{1/3}` for the Cauchy transform.

## Requests
None.
