# M06 Currents: densities, cut-offs, exchange of variables

**Status: complete, no `sorry`.**
**Depends on**: `Defs.lean`, `Disc.lean` (M01), Tau Ceti `Wirtinger.Basic`. **Provides** (to M07-M10): `IsDensity`,
`ClosedPositiveCurrent.exists_density`, `IsDensity.integral_dz_eq`, `integral_dzbar_eq`, `ClosedPositiveCurrent.swap`, `IsDensity.swap`,
`prodTest`, `swapTest`, `exists_measure_of_nonneg`, `measure_eq_of_forall_testFunction`.

## Overview
The coefficients `θ_jk` of a `ClosedPositiveCurrent` are only linear functionals on `𝓓(D²,ℂ)`. Positivity makes them measures: there are
`σ`, a measure on `D²` finite on compact sets, and a bounded Hermitian matrix of measurable functions `H ≥ 0` with
`θ_jk = H_jk σ` (`IsDensity Θ σ H`). All later modules use this representation. The paper takes it for granted (pp. 104, 112: `|θ₁₂|² ≤ θ₁₁θ₂₂`).

## `Currents/PositiveFunctional.lean`: positive functionals are measures (any open `Ω` of a finite dimensional space)
* `exists_testFunction_coe_eq`: `f` smooth on `Ω`, `0` off a compact `K ⊆ Ω` ⟹ `f` is a test function (it is smooth at the points of the open set
  `Kᶜ` since it is `0` there). `exists_testFunction_eq_one`, `exists_testFunction_eq_one_eq_zero`: cut-offs
  (`exists_contMDiff_zero_iff_one_iff_of_isClosed`).
* `im_apply_ofRealTest`: `L φ` is real for `φ` real. Write `φ = Mχ - (Mχ - φ)`, `χ = 1` on `supp φ`, `M ≥ |φ|`.
* `exists_positive_extension`: `L` extends to a positive functional on `C_c(Ω)` (`riesz_extension`; the cofinality condition is
  domination by `Mχ`). No continuity of `L` is needed.
* `exists_measure_of_nonneg`: Riesz-Markov (`RealRMK.rieszMeasure`) on the locally compact space `Ω`, then `Measure.map Subtype.val`:
  `∃ μ, μ Ωᶜ = 0`, finite on compacts of `Ω`, `L φ = ∫ φ dμ`.
* `measure_le_of_forall_testFunction`, `measure_eq_of_forall_testFunction`: test functions determine the measure
  (`ext_of_generate_finite` on closed sets, after restriction to an exhaustion).

## `Currents/TestFunctions.lean`: calculus
`dz_eq_wirtingerDeriv`, `dzbar_eq_conjWirtingerDeriv` (bridge to Tau Ceti), `dz_mul`, conjugation rules; products
`prodTest χ ψ (z) = χ(z₁)ψ(z₂)` with `dz_zero_fst_mul_snd` etc.; `prodTest`, `swapTest φ = φ ∘ swap` and
`dz_comp_swap : dz j (φ∘swap) z = dz (1-j) φ z.swap` are in `Calculus.lean`.
* `exists_cutoff`: `η_n(ζ) = S(nρ(ζ) - 1)`, `S = Real.smoothTransition`: smooth, `0 ≤ η_n ≤ 1`, compact support in `D`, `η_n = 1` near each `ζ ∈ D` for `n` large,
  and `‖dη_n‖ ≤ 2M n 1_{ρ ≤ 2/n} ≤ 4M/ρ` with `M = sup|S'|` (`exists_deriv_smoothTransition_le`).

## `Currents/Density.lean`
* `quadForm Θ ξ = ∑ ξ_j ξ̄_k θ_jk`, positive, hence a measure `μ_ξ` (`exists_measure_quadForm`).
* `quadForm_add_perp`: `μ_ξ + μ_{ξ^⊥} = |ξ|² (θ₁₁+θ₂₂)`, `ξ^⊥ = (-ξ̄₂, ξ̄₁)`. So `μ_ξ ≤ |ξ|² σ`, `σ := θ₁₁ + θ₂₂`.
* `exists_quadForm_density`: Radon-Nikodym density `d_ξ` of `μ_ξ` with respect to `σ`, `0 ≤ d_ξ ≤ |ξ|²` after modification on a null set.
* `polar`, `integral_polarization`: `H₁₂` from `d_ξ` at `ξ = e₁+e₂, e₁+ie₂, e₁, e₂`. `hermMatrix a b c` is the matrix `(a c; c̄ b)`.
* `ae_sum_hermMatrix_eq`: for each fixed `ξ`, `∑ξ_jξ̄_kH_jk = d_ξ ≥ 0` a.e.; take `ξ` in a countable dense set.
  `norm_sq_le_of_hermMatrix`: a Hermitian form nonnegative on a dense set has `|c|² ≤ ab`.
* **`ClosedPositiveCurrent.exists_density`**: put `H = 0` on the exceptional null set.
```lean
theorem ClosedPositiveCurrent.exists_density (Θ : ClosedPositiveCurrent) :
    ∃ (σ : Measure (ℂ × ℂ)) (H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ), IsDensity Θ σ H
```
* `integrable_mul_of_locallyIntegrableOn`, `IsDensity.integrable_testFunction`: integrability against test functions.

## `Currents.lean`
* **`IsDensity.integral_dz_eq`, `integral_dzbar_eq`**: closedness tested with functions `G ∈ C^∞(D²)` that are not compactly supported,
  provided `∂G H` and `ρ⁻¹ G H` are `σ`-integrable (hypotheses `h1`-`h4`). Apply the equation to `η_n(z₁)η_n(z₂)G` (`exists_cutoffTest`) and
  let `n → ∞` by dominated convergence (`tendsto_coeff_testDz`), with the majorant `|∂G| + Cρ⁻¹|G|`.
* `ClosedPositiveCurrent.swap`, `IsDensity.swap`: the image under `(z₁,z₂) ↦ (z₂,z₁)`, `θ'_jk(φ) = θ_{1-j,1-k}(φ∘swap)`. Every statement on the second variable
  follows from the one on the first.

## NOTEBOOK candidates
* **G, p. 104.** "`θ₁₁` is a positive measure": the paper derives it from a plurisubharmonic potential. It is not needed: positivity alone suffices, and
  even continuity of the functionals is automatic (M. Riesz extension + Riesz-Markov). Extends D-01.

## Requests
None. The stub of author D can be deleted: `IsDensity`, `integral_dz_eq`, `integral_dzbar_eq`, `coord` have the form used there.
