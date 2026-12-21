# M03 Potentials
File `ZeroSetsBidisk/Potentials.lean`. Depends on: M01, M02, and `abs_mKer_le` of M04 (stub `Stub/A.lean`, copied from author B's
`Kernels.lean`). Provides: `lintegral_cubePotential_rpow_le`, `lintegral_potential_rpow_le`, `proposition22` (pinned).
**Status: completely proved; the only `sorry` used is the stub, and only by `enorm_mKer_le`, `lintegral_potential_rpow_le`.**

## Overview, differences from the paper
* Prop. 2.2 is a corollary of the cube potential estimate, instead of a covering argument ([L1] in the paper).
* In the logarithmic part the radius δ is chosen small in terms of ε, so Prop. 2.2 is not needed there.
* 1 ≤ p < ∞ (paper: p > 1), because of the weighted kernels.

## Proofs
Write N = |1-ζ̄z|.
* `exists_mul_le_lintegral_pdisc`: a ≤ k on D_ζ(ε) ⇒ ρ(ζ)²a ≤ C∫_{D_ζ(ε)}k, from |D_ζ| ≥ cρ(ζ)².
* `exists_bKer_le`, `exists_pKer_le`: the kernels at ζ and at η ∈ D_ζ(ε) are comparable.
* `exists_lintegral_cube_le`: ρ(ζ)³/N³ = ρ(ζ)²b(ζ,z) ≤ C∫_{D_ζ}b(η,z)dm(η); then `lintegral_le_of_le_average` with E = `pdiscRel ε`:
  ∫ρ³/N³dμ ≤ C∫_D b(η,z)μ(D_η)dm(η). The operator b is bounded: `lintegral_cubePotential_rpow_le`.
* `lintegral_measure_pdisc_rpow_le`: on D_z(ε), 1 ≤ (2/(1-ε²))³ρ(ζ)³/N³, so μ(D_z(ε)) ≤ C∫ρ³/N³dμ, whose Lᵖ norm is controlled by
  μ(D_z(δ)), for any δ, ε ∈ (0,1).
* `lintegral_kernel_rpow_le_fst/_snd`: from measures to slice kernels, by `lintegral_prod_le` and Tonelli for the right side.
* `log_rpow_le`: x = N/|ζ-z| ≥ 1, log x² ≤ 2p x^{1/p} (`Real.log_le_rpow_div`), so (log x²)^p ≤ (2p)^p x ≤ Cρ(ζ)/|ζ-z|. The value at
  ζ = z is log(x/0) = log 0 = 0. `TauCeti.integral_norm_sub_rpow_ball` gives `exists_lintegral_log_rpow_le`: ∫_{D_ζ}(log)^p ≤ Cρ(ζ)².
* `exists_lintegral_log_potential_le`: `lintegral_near_rpow_le` with v = 1, E' = `pdiscRel δ`, E = `pdiscRel ε`.
* `enorm_mKer_le`: |m| ≤ 5Q(1+l), Q = ρ³/N³ ≤ 8, l = log(N²/|ζ-z|²). If ζ ∉ D_z(δ), l ≤ δ⁻²; if ζ ∈ D_z(δ), 5Ql ≤ 40l.
* `lintegral_potential_rpow_le`: (x+y)^p ≤ 2^{p-1}(x^p+y^p).

## Form of the contract
`∀ μ : Measure ℂ, SFinite μ → μ discᶜ = 0 → …` (explicit arrow, as author D's stub expects).

## NOTEBOOK candidates
* p. 116, fourth display: the integral `∫_{ζ₁∈D}` lacks the integration in z₂ (it bounds an integral over D²); it should read
  `∫_{z₂∈D}∫_{ζ₁∈D} θ₁₁(D_{ζ₁},z₂)^{p-1}(1-|ζ₁|²)² θ₁₁(ζ₁,z₂) dm(ζ₁) dm(z₂)`. (Misprint.)
* p. 105: Prop. 2.2 has a proof in two lines with the kernel ρ(ζ)³/|1-ζ̄z|³. (Simplification.)

## Requests
B: keep `abs_mKer_le` with the constant 5 and `Real.log (‖1 - conj ζ * z‖ ^ 2 / ‖ζ - z‖ ^ 2)`; numerically the supremum of the quotient
is below 0.7, so the statement is safe, including ζ = z. At integration replace `import ZeroSetsBidisk.Stub.A` by `ZeroSetsBidisk.Kernels`.

## Lean statements

### `Potentials.lean`
```lean
theorem lintegral_indicator_pdiscRel {ε : ℝ} {ζ : ℂ} (hζ : ζ ∈ disc) (k : ℂ → ℝ≥0∞) :
    ∫⁻ η in disc, (pdiscRel ε).indicator (fun x ↦ k x.2) (ζ, η) = ∫⁻ η in pdisc ε ζ, k η

theorem setOf_mem_pdiscRel {ε : ℝ} {η : ℂ} (hη : η ∈ disc) :
    {ζ | (ζ, η) ∈ pdiscRel ε} = pdisc ε η

theorem exists_mul_le_lintegral_pdisc {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ ζ ∈ disc, ∀ (a : ℝ≥0∞) (k : ℂ → ℝ≥0∞), (∀ η ∈ pdisc ε ζ, a ≤ k η) →
      ENNReal.ofReal (rho ζ ^ 2) * a ≤ C * ∫⁻ η in pdisc ε ζ, k η

theorem exists_bKer_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ ζ ∈ disc, ∀ z ∈ disc, ∀ η ∈ pdisc ε ζ, bKer ζ z ≤ C * bKer η z

theorem exists_pKer_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ ζ ∈ disc, ∀ z ∈ disc, ∀ η ∈ pdisc ε ζ, pKer ζ z ≤ C * pKer η z

theorem measurable_cube :
    Measurable fun x : ℂ × ℂ ↦ ENNReal.ofReal (rho x.1 ^ 3 / ‖1 - conj x.1 * x.2‖ ^ 3)

theorem measurable_cube_left (z : ℂ) :
    Measurable fun ζ : ℂ ↦ ENNReal.ofReal (rho ζ ^ 3 / ‖1 - conj ζ * z‖ ^ 3)

theorem exists_lintegral_cube_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ μ : Measure ℂ, SFinite μ → μ discᶜ = 0 → ∀ z ∈ disc,
      ∫⁻ ζ, ENNReal.ofReal (rho ζ ^ 3 / ‖1 - conj ζ * z‖ ^ 3) ∂μ ≤
        C * ∫⁻ η in disc, bKer η z * μ (pdisc ε η)

theorem lintegral_cubePotential_rpow_le {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ μ : Measure ℂ, SFinite μ → μ discᶜ = 0 →
      ∫⁻ z in disc, (∫⁻ ζ, ENNReal.ofReal (rho ζ ^ 3 / ‖1 - conj ζ * z‖ ^ 3) ∂μ) ^ p ≤
        C * ∫⁻ z in disc, μ (pdisc ε z) ^ p

theorem lintegral_measure_pdisc_rpow_le {p : ℝ} (hp : 1 ≤ p) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ μ : Measure ℂ, SFinite μ → μ discᶜ = 0 →
      ∫⁻ z in disc, μ (pdisc ε z) ^ p ≤ C * ∫⁻ z in disc, μ (pdisc δ z) ^ p

theorem lintegral_kernel_rpow_le_fst {Φ : Measure ℂ → ℂ → ℝ≥0∞} {p ε : ℝ} {C : ℝ≥0}
    (h : ∀ μ : Measure ℂ, SFinite μ → μ discᶜ = 0 →
      ∫⁻ z in disc, Φ μ z ^ p ≤ C * ∫⁻ z in disc, μ (pdisc ε z) ^ p)
    {κ : Kernel ℂ ℂ} (hκ : IsSliceKernel κ) :
    ∫⁻ z in (bidisc : Set (ℂ × ℂ)), Φ (κ z.2) z.1 ^ p ≤
      C * ∫⁻ z in (bidisc : Set (ℂ × ℂ)), κ z.2 (pdisc ε z.1) ^ p

theorem lintegral_kernel_rpow_le_snd {Φ : Measure ℂ → ℂ → ℝ≥0∞} {p ε : ℝ} {C : ℝ≥0}
    (h : ∀ μ : Measure ℂ, SFinite μ → μ discᶜ = 0 →
      ∫⁻ z in disc, Φ μ z ^ p ≤ C * ∫⁻ z in disc, μ (pdisc ε z) ^ p)
    {κ : Kernel ℂ ℂ} (hκ : IsSliceKernel κ) :
    ∫⁻ z in (bidisc : Set (ℂ × ℂ)), Φ (κ z.1) z.2 ^ p ≤
      C * ∫⁻ z in (bidisc : Set (ℂ × ℂ)), κ z.1 (pdisc ε z.2) ^ p

theorem proposition22 {κ : Kernel ℂ ℂ} (hκ : IsSliceKernel κ) {p : ℝ} (hp : 1 ≤ p) {δ ε : ℝ}
    (hδ : 0 < δ) (hδε : δ < ε) (hε : ε < 1) :
    ∫⁻ z in (bidisc : Set (ℂ × ℂ)), κ z.2 (pdisc δ z.1) ^ p < ∞ ↔
      ∫⁻ z in (bidisc : Set (ℂ × ℂ)), κ z.2 (pdisc ε z.1) ^ p < ∞

theorem measurable_log : Measurable fun x : ℂ × ℂ ↦
    ENNReal.ofReal (Real.log (‖1 - conj x.1 * x.2‖ ^ 2 / ‖x.1 - x.2‖ ^ 2))

theorem log_rpow_le {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {ζ z : ℂ}
    (hζ : ζ ∈ disc) (hz : z ∈ pdisc ε ζ) :
    ENNReal.ofReal (Real.log (‖1 - conj ζ * z‖ ^ 2 / ‖ζ - z‖ ^ 2)) ^ p ≤
      ENNReal.ofReal ((2 * p) ^ p * (2 / (1 - ε ^ 2)) * rho ζ * ‖ζ - z‖ ^ (-1 : ℝ))

theorem exists_lintegral_log_rpow_le {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ ζ ∈ disc, ∫⁻ z in pdisc ε ζ,
      ENNReal.ofReal (Real.log (‖1 - conj ζ * z‖ ^ 2 / ‖ζ - z‖ ^ 2)) ^ p ≤
        C * ENNReal.ofReal (rho ζ ^ 2)

theorem exists_pdisc_subset_of_common {ε : ℝ} (hε0 : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ ≤ ε ∧ δ < 1 ∧ ∀ z ∈ disc, ∀ η ∈ disc, ∀ ζ, ζ ∈ pdisc δ z → ζ ∈ pdisc δ η →
      pdisc δ z ⊆ pdisc ε η

theorem exists_lintegral_log_potential_le {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ < 1 ∧ ∃ C : ℝ≥0, ∀ μ : Measure ℂ, SFinite μ →
      ∫⁻ z in disc, (∫⁻ ζ in pdisc δ z,
        ENNReal.ofReal (Real.log (‖1 - conj ζ * z‖ ^ 2 / ‖ζ - z‖ ^ 2)) ∂μ) ^ p ≤
        C * ∫⁻ z in disc, μ (pdisc ε z) ^ p

theorem enorm_mKer_le {δ : ℝ} (hδ0 : 0 < δ) {ζ z : ℂ} (hζ : ζ ∈ disc) (hz : z ∈ disc) :
    ‖mKer ζ z‖ₑ ≤ ENNReal.ofReal (5 * (1 + δ⁻¹ ^ 2)) *
        ENNReal.ofReal (rho ζ ^ 3 / ‖1 - conj ζ * z‖ ^ 3) +
      40 * (pdisc δ z).indicator (fun ζ ↦
        ENNReal.ofReal (Real.log (‖1 - conj ζ * z‖ ^ 2 / ‖ζ - z‖ ^ 2))) ζ

theorem lintegral_potential_rpow_le {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ μ : Measure ℂ, SFinite μ → μ discᶜ = 0 →
      ∫⁻ z in disc, (∫⁻ ζ, ‖mKer ζ z‖ₑ ∂μ) ^ p ≤ C * ∫⁻ z in disc, μ (pdisc ε z) ^ p
```
