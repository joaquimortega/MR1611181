# M01 Disc
File `ZeroSetsBidisk/Disc.lean`. Depends on: `KernelDefs`. Provides: geometry of `pdisc`, measurability, s-finiteness of
slice kernels. **Status: completely proved, no `sorry`.**

## Overview, differences from the paper
The paper uses the facts of this module without proof ("note that for ζ₁ ∈ D_{z₁}, |1-ζ̄₁z₁| ≃ 1-|z₁|² ≃ 1-|ζ₁|²", p. 110;
"D_{z₂} ⊂ D_{ζ₂}(δ)", p. 114). No automorphism of the disc is defined: everything follows from two inequalities,
with N(ζ,z) = |1-ζ̄z| (symmetric, `norm_one_sub_comm`):
* (a) N² - |ζ-z|² = ρ(ζ)ρ(z) (`sq_norm_sub_sq_norm`), hence 1-|φ|² = ρ(ζ)ρ(z)/N² (`one_sub_sq_div`);
* (b) ρ(ζ) ≤ 2N(ζ,z) on D (`rho_le_two_mul`), because N ≥ 1-|ζ||z| ≥ 1-|ζ|.

## Proofs
* `norm_one_sub_le_rho`: ζ ∈ D_z(ε) ⇒ (1-ε²)N² ≤ ρ(ζ)ρ(z) ≤ 2ρ(ζ)N, so N ≤ 2ρ(ζ)/(1-ε²).
* `rho_le_of_mem_pdisc`: with (b), ρ(ζ) ≤ 2N ≤ 4ρ(η)/(1-ε²); the primed version is the reverse, by symmetry.
* `norm_sub_le_of_mem_pdisc`: |η-ζ| < εN ≤ 2ερ(ζ)/(1-ε²).
* `norm_one_sub_le_of_mem_pdisc`: N(η,w) ≤ N(ζ,w)+|η-ζ| ≤ (1+4ε/(1-ε²))N(ζ,w).
* `pdisc_subset_of_mem`: for w ∈ D_z(ε), z ∈ D_ζ(ε), A = 1+4ε/(1-ε²), B = 2/(1-ε²): N(w,ζ) ≤ AN(z,ζ) and
  N(z,ζ) ≤ Bρ(z), Bρ(ζ), ρ(z) ≤ 2Bρ(w), so N(w,ζ)² ≤ 2A²B³ρ(w)ρ(ζ), hence 1-|φ|² ≥ 1/(2A²B³) and δ = max(ε, √(1-c)).
* `exists_pdisc_subset`: δ = min(1/2, ε/20): |w-ζ| ≤ δ(N(w,z)+N(z,ζ)) ≤ 8δN(w,ζ) < εN(w,ζ).
* Areas: ball(z, ερ(z)/2) ⊆ D_z(ε) ⊆ closedBall(z, 2ερ(z)/(1-ε²)) and `Complex.volume_ball`.
* `pdiscRel ε = {(ζ,z) : z ∈ D, ζ ∈ D_z(ε)}` is measurable; measurability in the centre is
  `measurable_measure_prodMk_right`, `Kernel.measurable_kernel_prodMk_left`. (`pdisc ε z` for z ∉ D is irrelevant, hence
  the indicators of `disc`, `disc ×ˢ disc` in the statements.)
* `IsSliceKernel.isSFiniteKernel`: split D in the annuli `disjointed (closedBall 0 (1-1/(n+1)))`; on each the kernel has finite
  (not uniformly bounded) mass, and is split according to the integer part of the mass.

## NOTEBOOK candidates
None.

## Requests
None. Constants are `∃ C : ℝ, 0 < C ∧ …` for `volume_pdisc_le/_ge`, explicit elsewhere.

## Lean statements

### `Disc.lean`
```lean
theorem mem_disc {z : ℂ} : z ∈ disc ↔ ‖z‖ < 1

theorem isOpen_disc : IsOpen disc

theorem measurableSet_disc : MeasurableSet disc

theorem coe_bidisc : (bidisc : Set (ℂ × ℂ)) = disc ×ˢ disc

@[fun_prop]
theorem continuous_rho : Continuous rho

theorem rho_pos {z : ℂ} (hz : z ∈ disc) : 0 < rho z

theorem rho_le_one (z : ℂ) : rho z ≤ 1

theorem norm_one_sub_comm (ζ z : ℂ) : ‖1 - conj ζ * z‖ = ‖1 - conj z * ζ‖

theorem rho_le_two_mul {ζ z : ℂ} (hζ : ζ ∈ disc) (hz : z ∈ disc) :
    rho ζ ≤ 2 * ‖1 - conj ζ * z‖

theorem norm_one_sub_pos {ζ z : ℂ} (hζ : ζ ∈ disc) (hz : z ∈ disc) : 0 < ‖1 - conj ζ * z‖

theorem sq_norm_sub_sq_norm (ζ z : ℂ) :
    ‖1 - conj ζ * z‖ ^ 2 - ‖ζ - z‖ ^ 2 = rho ζ * rho z

theorem one_sub_sq_div {ζ z : ℂ} (hζ : ζ ∈ disc) (hz : z ∈ disc) :
    1 - (‖ζ - z‖ / ‖1 - conj ζ * z‖) ^ 2 = rho ζ * rho z / ‖1 - conj ζ * z‖ ^ 2

theorem norm_sub_lt_norm_one_sub {ζ z : ℂ} (hζ : ζ ∈ disc) (hz : z ∈ disc) :
    ‖ζ - z‖ < ‖1 - conj ζ * z‖

theorem mem_pdisc {ε : ℝ} {ζ z : ℂ} (hz : z ∈ disc) :
    ζ ∈ pdisc ε z ↔ ζ ∈ disc ∧ ‖ζ - z‖ < ε * ‖1 - conj ζ * z‖

theorem pdisc_subset_disc (ε : ℝ) (z : ℂ) : pdisc ε z ⊆ disc

theorem pdisc_mono {δ ε : ℝ} (h : δ ≤ ε) (z : ℂ) : pdisc δ z ⊆ pdisc ε z

theorem self_mem_pdisc {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ∈ disc) : z ∈ pdisc ε z

theorem mem_pdisc_comm {ε : ℝ} {ζ z : ℂ} (hζ : ζ ∈ disc) (hz : z ∈ disc) :
    ζ ∈ pdisc ε z ↔ z ∈ pdisc ε ζ

def pdiscRel (ε : ℝ) : Set (ℂ × ℂ)

theorem mem_pdiscRel {ε : ℝ} {x : ℂ × ℂ} : x ∈ pdiscRel ε ↔ x.2 ∈ disc ∧ x.1 ∈ pdisc ε x.2

theorem measurableSet_pdiscRel (ε : ℝ) : MeasurableSet (pdiscRel ε)

theorem isOpen_pdisc {ε : ℝ} {z : ℂ} (hz : z ∈ disc) : IsOpen (pdisc ε z)

theorem measurableSet_pdisc (ε : ℝ) (z : ℂ) : MeasurableSet (pdisc ε z)

theorem norm_one_sub_le_rho {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {ζ z : ℂ} (hz : z ∈ disc)
    (h : ζ ∈ pdisc ε z) : ‖1 - conj ζ * z‖ ≤ 2 / (1 - ε ^ 2) * rho ζ

theorem rho_le_of_mem_pdisc {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {ζ η : ℂ} (hζ : ζ ∈ disc)
    (h : η ∈ pdisc ε ζ) : rho ζ ≤ 4 / (1 - ε ^ 2) * rho η

theorem rho_le_of_mem_pdisc' {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {ζ η : ℂ} (hζ : ζ ∈ disc)
    (h : η ∈ pdisc ε ζ) : rho η ≤ 4 / (1 - ε ^ 2) * rho ζ

theorem norm_sub_le_of_mem_pdisc {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {ζ η : ℂ} (hζ : ζ ∈ disc)
    (h : η ∈ pdisc ε ζ) : ‖η - ζ‖ ≤ 2 * ε / (1 - ε ^ 2) * rho ζ

theorem norm_one_sub_le_of_mem_pdisc {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {ζ η w : ℂ}
    (hζ : ζ ∈ disc) (hw : w ∈ disc) (h : η ∈ pdisc ε ζ) :
    ‖1 - conj η * w‖ ≤ (1 + 4 * ε / (1 - ε ^ 2)) * ‖1 - conj ζ * w‖

theorem norm_one_sub_le_of_mem_pdisc' {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {ζ η w : ℂ}
    (hζ : ζ ∈ disc) (hw : w ∈ disc) (h : η ∈ pdisc ε ζ) :
    ‖1 - conj ζ * w‖ ≤ (1 + 4 * ε / (1 - ε ^ 2)) * ‖1 - conj η * w‖

theorem div_le_inv_of_notMem_pdisc {ε : ℝ} (hε : 0 < ε) {ζ z : ℂ} (hζ : ζ ∈ disc)
    (h : ζ ∉ pdisc ε z) : ‖1 - conj ζ * z‖ / ‖ζ - z‖ ≤ ε⁻¹

theorem pdisc_subset_of_mem {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ δ, ε ≤ δ ∧ δ < 1 ∧ ∀ ζ ∈ disc, ∀ z ∈ pdisc ε ζ, pdisc ε z ⊆ pdisc δ ζ

theorem exists_pdisc_subset {ε : ℝ} (hε0 : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ ≤ ε ∧ δ < 1 ∧ ∀ ζ ∈ disc, ∀ z ∈ pdisc δ ζ, pdisc δ z ⊆ pdisc ε ζ

theorem pdisc_subset_closedBall {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {z : ℂ} (hz : z ∈ disc) :
    pdisc ε z ⊆ closedBall z (2 * ε / (1 - ε ^ 2) * rho z)

theorem ball_subset_pdisc {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {z : ℂ} (hz : z ∈ disc) :
    ball z (ε / 2 * rho z) ⊆ pdisc ε z

theorem volume_pdisc_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ disc, volume (pdisc ε z) ≤ ENNReal.ofReal (C * rho z ^ 2)

theorem volume_pdisc_ge {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ disc, ENNReal.ofReal (c * rho z ^ 2) ≤ volume (pdisc ε z)

theorem volume_pdisc_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {z : ℂ} (hz : z ∈ disc) :
    0 < volume (pdisc ε z)

theorem volume_pdisc_lt_top (ε : ℝ) (z : ℂ) : volume (pdisc ε z) < ∞

theorem pdisc_subset_isCompact {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {z : ℂ} (hz : z ∈ disc) :
    ∃ K ⊆ disc, IsCompact K ∧ pdisc ε z ⊆ K

theorem measurable_measure_pdisc (μ : Measure ℂ) [SFinite μ] (ε : ℝ) :
    Measurable fun z ↦ disc.indicator (fun z ↦ μ (pdisc ε z)) z

theorem isSFiniteKernel_of_lt_top {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) (h : ∀ a, κ a univ < ∞) : IsSFiniteKernel κ

theorem IsSliceKernel.isSFiniteKernel {κ : Kernel ℂ ℂ} (hκ : IsSliceKernel κ) :
    IsSFiniteKernel κ

theorem measurable_kernel_pdisc (κ : Kernel ℂ ℂ) [IsSFiniteKernel κ] (ε : ℝ) :
    Measurable fun z : ℂ × ℂ ↦ (disc ×ˢ disc).indicator (fun z ↦ κ z.2 (pdisc ε z.1)) z
```
