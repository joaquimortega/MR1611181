# M13 PaperLemmas
Files `ZeroSetsBidisk/PaperLemmas/Lemma28.lean`, `ZeroSetsBidisk/PaperLemmas.lean`. Depends on: M01–M03 (not on `abs_mKer_le`), M06
(`IsDensity`, `IsDensity.sigmaFinite`), M07 (`IsSlicing.lintegral_left/_right`). Provides: `log_add_one_sub_le`, `p109_inequality`,
`lemma27`, `lemma28` (pinned). **Status: completely proved; `lemma27` uses the stubs of M06 and M07.** `lemma28` is axiom-clean.

## p. 109
With x = |φ|², y = 1-x ∈ [0,1): -log(1-y) = Σy^{n+1}/(n+1) ≥ y+y²/2 (`Real.hasSum_pow_div_log_of_abs_lt_one`, `sum_le_hasSum`).
ζ ≠ z is necessary in Lean (log 0 = 0); in the paper the left side is -∞.

## Lemma 2.7: the statement
θ₁₁, θ₂₂, θ₁₂ are the measures ‖H₀₀‖σ, ‖H₁₁‖σ, ‖H₀₁‖σ of a density representation; |θ₁₂| = ‖H₀₁‖σ is the total variation of the
complex measure θ₁₂. "(1-|ζ₁|²)²θ₁₁(D_z)" is the mass of D_z = D_{z₁}×D_{z₂} for the measure (1-|ζ₁|²)²θ₁₁. The hypothesis is (1) of the
paper, for any slicing. The representation is arbitrary (one exists by M06), so nothing is lost. 1 ≤ p < ∞.
Proof. `exists_lintegral_sliceBox_le_fst`, for any slice kernel κ: on D_z, ρ(ζ)² ≤ Aρ(z₁)² and |D_z| ≥ c²ρ(z₁)²ρ(z₂)², so the quotient is
at most (A/c²)ρ(z₂)⁻²∫_{D_{z₂}}κ_w(D_{z₁})dm(w): averages in z₂ (`lintegral_average_rpow_le_snd`). `_snd` by swapping.
`lintegral_box_left/_right`: M07 with F = 1_{D_z}ρ². `IsDensity.mixed_le`: ρ₀ρ₁|H₀₁| ≤ ρ₀²H₀₀+ρ₁²H₁₁ from |H₀₁|² ≤ H₀₀H₁₁.

## Lemma 2.8 (1 < p)
Notation: `invSq` = ρ⁻², `boxAvg μ ε z` = ρ(z₁)⁻²ρ(z₂)⁻²μ(D_z(ε)) ≃ μ(D_z)/|D_z|, `logPhi` = log|φ|⁻², `boxRel ε` = {(ζ,z) : ζ ∈ D_z(ε)}.
1. `lemma28_kernel_le`: k₁k₂(1+l) ≤ (1+δ⁻²)k₁k₂ + 4ρ(z₂)⁻²1_{ζ₂∈D_{z₂}(δ)}k₁l, since k₂ ≤ 4ρ(z₂)⁻² always.
2. Far part: k(ζ,z) ≤ C∫_{D_ζ}k(η,z)ρ(η)⁻²dm(η) in each variable (`exists_pKer_le_lintegral`), `lintegral_le_of_le_average` on D²
   (`exists_far_le`), and boundedness of k₁k₂ on Lᵖ(D²), two applications of the one-variable operator (`lintegral_pKer_prod_rpow_le`).
3. Near part: the same in the first variable only, for the measure 1_{ζ₂∈D_{z₂}(δ)}l dμ (`exists_near_le`), gives
   C∫_D k(η,z₁)·`nearAvg`(η,z₂)dm(η); then `lintegral_near_rpow_le` on D² with v = ρ₁⁻²ρ₂⁻² (`exists_nearAvg_rpow_le`), whose
   hypothesis is `exists_box_log_le` (Fubini on the box and M03's `exists_lintegral_log_rpow_le`).
4. `exists_lintegral_lemma28_le`: the norm estimate, for s-finite μ on D².
5. `sigmaFinite_restrict_of_lintegral_lt_top`: no finiteness of μ is assumed in the pinned statement; it follows from the hypothesis: every
   x ∈ D² is in some D_z with μ(D_z) < ∞ (else the integrand is ∞ on the open set D_x), and D² is Lindelöf.
In Lean the kernel is 1/(…) at ζ₂ = z₂ (log 0 = 0), where the paper has +∞; this differs only when μ charges {ζ₂ = z₂}, that is, for a
countable set of z₂.

## NOTEBOOK candidates
* p. 113, "sub-mean inequality": **false as printed, with constant 1**. D_ζ is a Euclidean disc whose centre is not ζ.
  Example in one variable: ζ = z = 0.9, ε = 0.1: |1-ζ̄z|⁻² = 27.70, the mean over D_ζ is 27.36. Correct with a constant C(ε)
  (≲ instead of ≤, as printed on pp. 114 and 116), which is all that is used.
* p. 113, Lemma 2.8 does not say 1 < p; it is false for p = 1 (the kernel |1-η̄z|⁻² is not integrable in z uniformly in η:
  its integral is ≃ log 1/ρ(η)). In the paper p > 1 is a global assumption (p. 105).
* p. 114, "the hypothesis of the lemma is independent of ε": the analogue of Prop. 2.2 on D² is used without proof. Avoided by proving the
  local part with a small radius δ and the hypothesis with ε.
* p. 115: (1-|z₂|), (1-|ζ₂|) should be (1-|z₂|²), (1-|ζ₂|²) in several displays; last line of (15): (1-|z₁|²) should be (1-|ζ₁|²); D²_ζ is
  not defined (a disc of smaller radius). (Misprints, harmless.)
* p. 112, proof of Lemma 2.7: uses tacitly ρ(ζ₁)² ≃ |D_{z₁}|. (Remark.)

## Requests
C: `IsDensity` (fields as in `Currents/Density.lean`), `IsDensity.sigmaFinite`, `IsSlicing.lintegral_left/_right (hκ) (hH) (hF : Measurable F)`.
README table: M13 depends also on M07 and M03. At integration delete `Stub/A.lean` and import `Slices` in `PaperLemmas.lean`.

## Lean statements

### `PaperLemmas/Lemma28.lean`
```lean
@[expose] noncomputable def invSq (z : ℂ) : ℝ≥0∞

@[fun_prop]
theorem measurable_invSq : Measurable invSq

theorem ofReal_sq_mul_invSq {z : ℂ} (hz : z ∈ disc) :
    ENNReal.ofReal (rho z ^ 2) * invSq z = 1

theorem exists_invSq_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ ζ ∈ disc, ∀ η ∈ pdisc ε ζ, invSq ζ ≤ C * invSq η

theorem exists_invSq_mul_volume_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ z ∈ disc, invSq z * volume (pdisc ε z) ≤ C

theorem exists_pKer_le_lintegral {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ ζ ∈ disc, ∀ z ∈ disc,
      pKer ζ z ≤ C * ∫⁻ η in pdisc ε ζ, pKer η z * invSq η

def boxRel (ε : ℝ) : Set ((ℂ × ℂ) × (ℂ × ℂ))

theorem mem_boxRel {ε : ℝ} {ζ z : ℂ × ℂ} :
    (ζ, z) ∈ boxRel ε ↔ (ζ.1, z.1) ∈ pdiscRel ε ∧ (ζ.2, z.2) ∈ pdiscRel ε

theorem measurableSet_boxRel (ε : ℝ) : MeasurableSet (boxRel ε)

theorem setOf_mem_boxRel_left {ε : ℝ} {z : ℂ × ℂ} (hz : z ∈ disc ×ˢ disc) :
    {ζ | (ζ, z) ∈ boxRel ε} = pdisc ε z.1 ×ˢ pdisc ε z.2

theorem setOf_mem_boxRel_right {ε : ℝ} {ζ : ℂ × ℂ} (hζ : ζ ∈ disc ×ˢ disc) :
    {z | (ζ, z) ∈ boxRel ε} = pdisc ε ζ.1 ×ˢ pdisc ε ζ.2

theorem box_subset (ε : ℝ) (z : ℂ × ℂ) : pdisc ε z.1 ×ˢ pdisc ε z.2 ⊆ disc ×ˢ disc

theorem measurableSet_box (ε : ℝ) (z : ℂ × ℂ) : MeasurableSet (pdisc ε z.1 ×ˢ pdisc ε z.2)

theorem lintegral_box_mul (ε : ℝ) (ζ : ℂ × ℂ) {f g : ℂ → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) :
    ∫⁻ z in pdisc ε ζ.1 ×ˢ pdisc ε ζ.2, f z.1 * g z.2 =
      (∫⁻ z in pdisc ε ζ.1, f z) * ∫⁻ z in pdisc ε ζ.2, g z

theorem lintegral_pKer_prod_rpow_le {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ G : ℂ × ℂ → ℝ≥0∞, Measurable G →
      ∫⁻ z in disc ×ˢ disc, (∫⁻ η in disc ×ˢ disc, pKer η.1 z.1 * pKer η.2 z.2 * G η) ^ p ≤
        C * ∫⁻ z in disc ×ˢ disc, G z ^ p

@[expose] noncomputable def boxAvg (μ : Measure (ℂ × ℂ)) (ε : ℝ) (z : ℂ × ℂ) : ℝ≥0∞

theorem measurable_boxAvg (μ : Measure (ℂ × ℂ)) [SFinite μ] (ε : ℝ) : Measurable (boxAvg μ ε)

theorem exists_far_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ μ : Measure (ℂ × ℂ), SFinite μ → μ (disc ×ˢ disc)ᶜ = 0 → ∀ z ∈ disc ×ˢ disc,
      ∫⁻ ζ, pKer ζ.1 z.1 * pKer ζ.2 z.2 ∂μ ≤
        C * ∫⁻ η in disc ×ˢ disc, pKer η.1 z.1 * pKer η.2 z.2 * boxAvg μ ε η

@[expose] noncomputable def logPhi (x : ℂ × ℂ) : ℝ≥0∞

@[expose] noncomputable def nearAvg (μ : Measure (ℂ × ℂ)) (δ : ℝ) (z : ℂ × ℂ) : ℝ≥0∞

theorem measurable_logPhi_snd :
    Measurable fun x : (ℂ × ℂ) × (ℂ × ℂ) ↦ logPhi (x.1.2, x.2.2)

theorem measurable_nearAvg (μ : Measure (ℂ × ℂ)) [SFinite μ] (δ : ℝ) :
    Measurable (nearAvg μ δ)

theorem exists_near_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ≥0, ∀ μ : Measure (ℂ × ℂ), SFinite μ → μ (disc ×ˢ disc)ᶜ = 0 → ∀ z ∈ disc ×ˢ disc,
      invSq z.2 * ∫⁻ ζ in {ζ | ζ.2 ∈ pdisc δ z.2}, pKer ζ.1 z.1 * logPhi (ζ.2, z.2) ∂μ ≤
        C * ∫⁻ η in disc, pKer η z.1 * nearAvg μ δ (η, z.2)

theorem exists_box_log_le {p : ℝ} (hp : 1 ≤ p) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ≥0, ∀ ζ ∈ disc ×ˢ disc,
      ∫⁻ z in pdisc δ ζ.1 ×ˢ pdisc δ ζ.2, (invSq z.1 * invSq z.2 * logPhi (ζ.2, z.2)) ^ p ≤
        C * ∫⁻ z in pdisc δ ζ.1 ×ˢ pdisc δ ζ.2, (invSq z.1 * invSq z.2) ^ p

theorem exists_nearAvg_rpow_le {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ < 1 ∧ ∃ C : ℝ≥0, ∀ μ : Measure (ℂ × ℂ), SFinite μ →
      ∫⁻ z in disc ×ˢ disc, nearAvg μ δ z ^ p ≤ C * ∫⁻ z in disc ×ˢ disc, boxAvg μ ε z ^ p

theorem lemma28_kernel_le {δ : ℝ} (hδ0 : 0 < δ) {ζ z : ℂ × ℂ} (hζ : ζ ∈ disc ×ˢ disc)
    (hz : z ∈ disc ×ˢ disc) :
    pKer ζ.1 z.1 * pKer ζ.2 z.2 * (1 + logPhi (ζ.2, z.2)) ≤
      ENNReal.ofReal (1 + δ⁻¹ ^ 2) * (pKer ζ.1 z.1 * pKer ζ.2 z.2) +
        4 * invSq z.2 * {ζ : ℂ × ℂ | ζ.2 ∈ pdisc δ z.2}.indicator
          (fun ζ ↦ pKer ζ.1 z.1 * logPhi (ζ.2, z.2)) ζ

theorem lemma28_integral_le {δ : ℝ} (hδ0 : 0 < δ) {μ : Measure (ℂ × ℂ)}
    (hμ : μ (disc ×ˢ disc)ᶜ = 0) {z : ℂ × ℂ} (hz : z ∈ disc ×ˢ disc) :
    ∫⁻ ζ, pKer ζ.1 z.1 * pKer ζ.2 z.2 * (1 + logPhi (ζ.2, z.2)) ∂μ ≤
      ENNReal.ofReal (1 + δ⁻¹ ^ 2) * (∫⁻ ζ, pKer ζ.1 z.1 * pKer ζ.2 z.2 ∂μ) + 4 * (invSq z.2 *
        ∫⁻ ζ in {ζ | ζ.2 ∈ pdisc δ z.2}, pKer ζ.1 z.1 * logPhi (ζ.2, z.2) ∂μ)

theorem measurable_farPotential {G : ℂ × ℂ → ℝ≥0∞} (hG : Measurable G) :
    Measurable fun z : ℂ × ℂ ↦
      ∫⁻ η in disc ×ˢ disc, pKer η.1 z.1 * pKer η.2 z.2 * G η

theorem exists_lintegral_lemma28_le {p : ℝ} (hp : 1 < p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ μ : Measure (ℂ × ℂ), SFinite μ → μ (disc ×ˢ disc)ᶜ = 0 →
      ∫⁻ z in disc ×ˢ disc,
        (∫⁻ ζ, pKer ζ.1 z.1 * pKer ζ.2 z.2 * (1 + logPhi (ζ.2, z.2)) ∂μ) ^ p ≤
        C * ∫⁻ z in disc ×ˢ disc, boxAvg μ ε z ^ p

theorem sigmaFinite_restrict_of_lintegral_lt_top {μ : Measure (ℂ × ℂ)} {p : ℝ} (hp : 0 < p) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hμ : ∫⁻ z in disc ×ˢ disc, (μ (pdisc ε z.1 ×ˢ pdisc ε z.2) /
      volume (pdisc ε z.1 ×ˢ pdisc ε z.2)) ^ p < ∞) :
    SigmaFinite (μ.restrict (disc ×ˢ disc))

theorem lemma28 {μ : Measure (ℂ × ℂ)} {p : ℝ} (hp : 1 < p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hμ : ∫⁻ z in (bidisc : Set (ℂ × ℂ)), (μ (pdisc ε z.1 ×ˢ pdisc ε z.2) /
      volume (pdisc ε z.1 ×ˢ pdisc ε z.2)) ^ p < ∞) :
    ∫⁻ z in (bidisc : Set (ℂ × ℂ)), (∫⁻ ζ in (bidisc : Set (ℂ × ℂ)),
      ENNReal.ofReal ((1 + Real.log (‖1 - conj ζ.2 * z.2‖ ^ 2 / ‖ζ.2 - z.2‖ ^ 2)) /
        (‖1 - conj ζ.1 * z.1‖ ^ 2 * ‖1 - conj ζ.2 * z.2‖ ^ 2)) ∂μ) ^ p < ∞
```

### `PaperLemmas.lean`
```lean
theorem log_add_one_sub_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    Real.log x + (1 - x) ≤ -(1 / 2) * (1 - x) ^ 2

theorem p109_inequality {ζ z : ℂ} (hζ : ζ ∈ disc) (hz : z ∈ disc) (hne : ζ ≠ z) :
    Real.log (‖(z - ζ) / (1 - conj ζ * z)‖ ^ 2) +
        (1 - ‖ζ‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - conj ζ * z‖ ^ 2 ≤
      -(1 / 2) * ((1 - ‖ζ‖ ^ 2) ^ 2 * (1 - ‖z‖ ^ 2) ^ 2 / ‖1 - conj ζ * z‖ ^ 4)

theorem exists_lintegral_sliceBox_le_fst {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ κ : Kernel ℂ ℂ, IsSliceKernel κ →
      ∫⁻ z in (bidisc : Set (ℂ × ℂ)), ((∫⁻ w in pdisc ε z.2, ∫⁻ ζ in pdisc ε z.1,
        ENNReal.ofReal (rho ζ ^ 2) ∂κ w) / volume (pdisc ε z.1 ×ˢ pdisc ε z.2)) ^ p ≤
        C * ∫⁻ z in (bidisc : Set (ℂ × ℂ)), κ z.2 (pdisc ε z.1) ^ p

theorem exists_lintegral_sliceBox_le_snd {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ κ : Kernel ℂ ℂ, IsSliceKernel κ →
      ∫⁻ z in (bidisc : Set (ℂ × ℂ)), ((∫⁻ w in pdisc ε z.1, ∫⁻ ζ in pdisc ε z.2,
        ENNReal.ofReal (rho ζ ^ 2) ∂κ w) / volume (pdisc ε z.1 ×ˢ pdisc ε z.2)) ^ p ≤
        C * ∫⁻ z in (bidisc : Set (ℂ × ℂ)), κ z.1 (pdisc ε z.2) ^ p

theorem lintegral_box_left (hκ : IsSlicing Θ κ₁ κ₂) (hH : IsDensity Θ σ H) (ε : ℝ) (z : ℂ × ℂ) :
    ∫⁻ ζ in pdisc ε z.1 ×ˢ pdisc ε z.2, ENNReal.ofReal (rho ζ.1 ^ 2) * ‖H 0 0 ζ‖ₑ ∂σ =
      ∫⁻ w in pdisc ε z.2, ∫⁻ ζ in pdisc ε z.1, ENNReal.ofReal (rho ζ ^ 2) ∂κ₁ w

theorem lintegral_box_right (hκ : IsSlicing Θ κ₁ κ₂) (hH : IsDensity Θ σ H) (ε : ℝ) (z : ℂ × ℂ) :
    ∫⁻ ζ in pdisc ε z.1 ×ˢ pdisc ε z.2, ENNReal.ofReal (rho ζ.2 ^ 2) * ‖H 1 1 ζ‖ₑ ∂σ =
      ∫⁻ w in pdisc ε z.1, ∫⁻ ζ in pdisc ε z.2, ENNReal.ofReal (rho ζ ^ 2) ∂κ₂ w

theorem measurable_lintegral_boxRel (μ : Measure (ℂ × ℂ)) [SFinite μ] (ε : ℝ) {F : ℂ × ℂ → ℝ≥0∞}
    (hF : Measurable F) :
    Measurable fun z ↦ ∫⁻ ζ in {ζ | (ζ, z) ∈ boxRel ε}, F ζ ∂μ

theorem IsDensity.mixed_le (hH : IsDensity Θ σ H) {ζ : ℂ × ℂ} (h1 : ζ.1 ∈ disc) (h2 : ζ.2 ∈ disc) :
    ENNReal.ofReal (rho ζ.1 * rho ζ.2) * ‖H 0 1 ζ‖ₑ ≤
      ENNReal.ofReal (rho ζ.1 ^ 2) * ‖H 0 0 ζ‖ₑ + ENNReal.ofReal (rho ζ.2 ^ 2) * ‖H 1 1 ζ‖ₑ

theorem lemma27 (hκ : IsSlicing Θ κ₁ κ₂) (hH : IsDensity Θ σ H) {p : ℝ} (hp : 1 ≤ p) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hf : ∫⁻ z in (bidisc : Set (ℂ × ℂ)), sliceMass κ₁ κ₂ ε z ^ p < ∞) :
    ∫⁻ z in (bidisc : Set (ℂ × ℂ)), ((∫⁻ ζ in pdisc ε z.1 ×ˢ pdisc ε z.2,
        (ENNReal.ofReal (rho ζ.1 ^ 2) * ‖H 0 0 ζ‖ₑ + ENNReal.ofReal (rho ζ.2 ^ 2) * ‖H 1 1 ζ‖ₑ)
          ∂σ) / volume (pdisc ε z.1 ×ˢ pdisc ε z.2)) ^ p < ∞ ∧
      ∫⁻ z in (bidisc : Set (ℂ × ℂ)), ((∫⁻ ζ in pdisc ε z.1 ×ˢ pdisc ε z.2,
        ENNReal.ofReal (rho ζ.1 * rho ζ.2) * ‖H 0 1 ζ‖ₑ ∂σ) /
          volume (pdisc ε z.1 ×ˢ pdisc ε z.2)) ^ p < ∞
```
