/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.KernelDefs
public import ZeroSetsBidisk.Statements

/-!
# Interface expected by M09 and M10 (temporary)

Statements of M01–M07 used by `ZeroSetsBidisk/Sufficiency/*` and `ZeroSetsBidisk/MainTheorem.lean`.
To be deleted at integration.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set ProbabilityTheory
open scoped ENNReal NNReal ComplexConjugate ComplexOrder Distributions

namespace ZB

/-! ## M01 -/

theorem measurableSet_disc : MeasurableSet disc := isOpen_ball.measurableSet

theorem mem_disc {z : ℂ} : z ∈ disc ↔ ‖z‖ < 1 := by simp [disc]

theorem rho_pos {z : ℂ} (hz : z ∈ disc) : 0 < rho z := by
  have := mem_disc.1 hz
  unfold rho; nlinarith [norm_nonneg z]

theorem rho_le_one (z : ℂ) : rho z ≤ 1 := by unfold rho; nlinarith [norm_nonneg z]

theorem norm_one_sub_pos {ζ z : ℂ} (hζ : ζ ∈ disc) (hz : z ∈ disc) : 0 < ‖1 - conj ζ * z‖ := by
  sorry

theorem mem_pdisc_comm {ε : ℝ} {ζ z : ℂ} (hζ : ζ ∈ disc) (hz : z ∈ disc) :
    ζ ∈ pdisc ε z ↔ z ∈ pdisc ε ζ := by
  sorry

theorem volume_pdisc_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ disc, volume (pdisc ε z) ≤ ENNReal.ofReal (C * rho z ^ 2) := by
  sorry

theorem volume_pdisc_ge {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ disc, ENNReal.ofReal (c * rho z ^ 2) ≤ volume (pdisc ε z) := by
  sorry

theorem IsSliceKernel.isSFiniteKernel {κ : Kernel ℂ ℂ} (hκ : IsSliceKernel κ) :
    IsSFiniteKernel κ := by
  sorry

/-! ## M02 -/

theorem lintegral_bKer_rpow_le {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ g : ℂ → ℝ≥0∞, Measurable g →
      ∫⁻ z in disc, (∫⁻ w in disc, bKer w z * g w) ^ p ≤ C * ∫⁻ z in disc, g z ^ p := by
  sorry

/-! ## M03 -/

theorem lintegral_potential_rpow_le {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ μ : Measure ℂ, SFinite μ → μ discᶜ = 0 →
      ∫⁻ z in disc, (∫⁻ ζ, ‖mKer ζ z‖ₑ ∂μ) ^ p ≤ C * ∫⁻ z in disc, μ (pdisc ε z) ^ p := by
  sorry

theorem lintegral_cubePotential_rpow_le {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ μ : Measure ℂ, SFinite μ → μ discᶜ = 0 →
      ∫⁻ z in disc, (∫⁻ ζ, ENNReal.ofReal (rho ζ ^ 3 / ‖1 - conj ζ * z‖ ^ 3) ∂μ) ^ p ≤
        C * ∫⁻ z in disc, μ (pdisc ε z) ^ p := by
  sorry

/-! ## M04 -/

theorem norm_tKer_le : ∃ C : ℝ≥0, ∀ ζ ∈ disc, ∀ z ∈ disc,
    ‖tKer ζ z‖ ≤ C * (rho ζ ^ 2 / ‖1 - conj ζ * z‖ ^ 3) := by
  sorry

theorem abs_hKer_le : ∃ C : ℝ≥0, ∀ ζ ∈ disc, ∀ z ∈ disc,
    |hKer ζ z| ≤ C * (rho ζ / ‖1 - conj ζ * z‖ ^ 3) := by
  sorry

/-! ## M05 -/

/-- `m` as a complex kernel. -/
def kerM (ζ z : ℂ) : ℂ := (mKer ζ z : ℂ)

/-- `h` as a complex kernel. -/
def kerH (ζ z : ℂ) : ℂ := (hKer ζ z : ℂ)

/-- The conjugate of `t`. -/
def kerTbar (ζ z : ℂ) : ℂ := conj (tKer ζ z)

/-- `F` is smooth on the bidisc and vanishes on `(D ∖ K) × D` (and for `w ∉ D`). -/
structure SuppFst (K : Set ℂ) (F : ℂ × ℂ → ℂ) : Prop where
  /-- Smoothness on the bidisc. -/
  contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) F bidisc
  /-- Support in the first variable. -/
  eq_zero : ∀ w ∉ K, ∀ ζ₂ ∈ disc, F (w, ζ₂) = 0

/-- `F` is smooth on the bidisc and vanishes on `D × (D ∖ K)`. -/
def SuppSnd (K : Set ℂ) (F : ℂ × ℂ → ℂ) : Prop := SuppFst K (F ∘ Prod.swap)

/-- `F` is smooth on the bidisc, with compact support in the first variable. -/
def FstCompact (F : ℂ × ℂ → ℂ) : Prop := ∃ K ⊆ disc, IsCompact K ∧ SuppFst K F

/-- `F` is smooth on the bidisc, with compact support in the second variable. -/
def SndCompact (F : ℂ × ℂ → ℂ) : Prop := FstCompact (F ∘ Prod.swap)

theorem FstCompact.of_testFunction (φ : 𝓓(bidisc, ℂ)) : FstCompact φ := by
  sorry

theorem SndCompact.of_testFunction (φ : 𝓓(bidisc, ℂ)) : SndCompact φ := by
  sorry

theorem dz_congr {F G : ℂ × ℂ → ℂ} (h : EqOn F G bidisc) (j : Fin 2) {ζ : ℂ × ℂ}
    (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) : dz j F ζ = dz j G ζ := by
  sorry

theorem dzbar_congr {F G : ℂ × ℂ → ℂ} (h : EqOn F G bidisc) (j : Fin 2) {ζ : ℂ × ℂ}
    (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) : dzbar j F ζ = dzbar j G ζ := by
  sorry

theorem contDiffOn_dz {F : ℂ × ℂ → ℂ} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F bidisc) (j : Fin 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (dz j F) bidisc := by
  sorry

theorem contDiffOn_dzbar {F : ℂ × ℂ → ℂ} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F bidisc) (j : Fin 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (dzbar j F) bidisc := by
  sorry

theorem dz_dzbar_comm {F : ℂ × ℂ → ℂ} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F bidisc) (j k : Fin 2)
    {ζ : ℂ × ℂ} (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) :
    dz j (dzbar k F) ζ = dzbar k (dz j F) ζ := by
  sorry

theorem dz_conj (j : Fin 2) (F : ℂ × ℂ → ℂ) (ζ : ℂ × ℂ) :
    dz j (fun ζ ↦ conj (F ζ)) ζ = conj (dzbar j F ζ) := by
  sorry

theorem dzbar_conj (j : Fin 2) (F : ℂ × ℂ → ℂ) (ζ : ℂ × ℂ) :
    dzbar j (fun ζ ↦ conj (F ζ)) ζ = conj (dz j F ζ) := by
  sorry

theorem conj_opFst (k : ℂ → ℂ → ℂ) (F : ℂ × ℂ → ℂ) (ζ : ℂ × ℂ) :
    conj (opFst k F ζ) = opFst (fun ζ w ↦ conj (k ζ w)) (fun ζ ↦ conj (F ζ)) ζ := by
  sorry

theorem conj_opSnd (k : ℂ → ℂ → ℂ) (F : ℂ × ℂ → ℂ) (ζ : ℂ × ℂ) :
    conj (opSnd k F ζ) = opSnd (fun ζ w ↦ conj (k ζ w)) (fun ζ ↦ conj (F ζ)) ζ := by
  sorry

theorem opFst_congr {k : ℂ → ℂ → ℂ} {F G : ℂ × ℂ → ℂ} (h : EqOn F G bidisc) :
    EqOn (opFst k F) (opFst k G) bidisc := by
  sorry

theorem opSnd_congr {k : ℂ → ℂ → ℂ} {F G : ℂ × ℂ → ℂ} (h : EqOn F G bidisc) :
    EqOn (opSnd k F) (opSnd k G) bidisc := by
  sorry

section opFst

variable {F : ℂ × ℂ → ℂ}

theorem FstCompact.contDiffOn_opFst_kerM (hF : FstCompact F) :
    ContDiffOn ℝ (⊤ : ℕ∞) (opFst kerM F) bidisc := by
  sorry

theorem FstCompact.contDiffOn_opFst_tKer (hF : FstCompact F) :
    ContDiffOn ℝ (⊤ : ℕ∞) (opFst tKer F) bidisc := by
  sorry

theorem FstCompact.contDiffOn_opFst_kerH (hF : FstCompact F) :
    ContDiffOn ℝ (⊤ : ℕ∞) (opFst kerH F) bidisc := by
  sorry

theorem FstCompact.dz_one_opFst_kerM (hF : FstCompact F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    dz 1 (opFst kerM F) ζ = opFst kerM (dz 1 F) ζ := by
  sorry

theorem FstCompact.dzbar_one_opFst_kerM (hF : FstCompact F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    dzbar 1 (opFst kerM F) ζ = opFst kerM (dzbar 1 F) ζ := by
  sorry

theorem FstCompact.dz_one_opFst_tKer (hF : FstCompact F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    dz 1 (opFst tKer F) ζ = opFst tKer (dz 1 F) ζ := by
  sorry

/-- (O3), first part. -/
theorem FstCompact.dz_dzbar_opFst_kerM (hF : FstCompact F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    dz 0 (dzbar 0 (opFst kerM F)) ζ = F ζ - opFst kerH F ζ := by
  sorry

/-- (O3), second part. -/
theorem FstCompact.opFst_kerM_dz_dzbar (hF : FstCompact F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    opFst kerM (dz 0 (dzbar 0 F)) ζ = F ζ := by
  sorry

/-- (O3), third part. -/
theorem FstCompact.opFst_kerH_dz_dzbar (hF : FstCompact F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    opFst kerH (dz 0 (dzbar 0 F)) ζ = 0 := by
  sorry

/-- (O4), first part. -/
theorem FstCompact.opFst_kerH_dz (hF : FstCompact F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    opFst kerH (dz 0 F) ζ = dz 0 (opFst tKer (dz 0 F)) ζ := by
  sorry

/-- (O4), second part. -/
theorem FstCompact.opFst_tKer_dzbar (hF : FstCompact F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    opFst tKer (dzbar 0 F) ζ = 0 := by
  sorry

/-- (O4), third part. -/
theorem FstCompact.opFst_kerTbar_dz (hF : FstCompact F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    opFst kerTbar (dz 0 F) ζ = 0 := by
  sorry

/-- (O4), fourth part. -/
theorem FstCompact.dzbar_opFst_kerM_dz (hF : FstCompact F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    dzbar 0 (opFst kerM (dz 0 F)) ζ = F ζ - opFst tKer (dz 0 F) ζ := by
  sorry

/-- (O2) for `∂₀ M F`; the rate `ρ` is enough (`ρ²` is true). -/
theorem exists_norm_dz_opFst_kerM_le (φ : 𝓓(bidisc, ℂ)) :
    ∃ C : ℝ≥0, ∀ ζ ∈ bidisc, ‖dz 0 (opFst kerM φ) ζ‖ ≤ C * rho ζ.1 := by
  sorry

end opFst

section opSnd

variable {F : ℂ × ℂ → ℂ}

theorem SndCompact.contDiffOn_opSnd_kerM (hF : SndCompact F) :
    ContDiffOn ℝ (⊤ : ℕ∞) (opSnd kerM F) bidisc := by
  sorry

theorem SndCompact.contDiffOn_opSnd_tKer (hF : SndCompact F) :
    ContDiffOn ℝ (⊤ : ℕ∞) (opSnd tKer F) bidisc := by
  sorry

theorem SndCompact.contDiffOn_opSnd_kerTbar (hF : SndCompact F) :
    ContDiffOn ℝ (⊤ : ℕ∞) (opSnd kerTbar F) bidisc := by
  sorry

theorem SndCompact.dz_zero_opSnd_kerM (hF : SndCompact F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    dz 0 (opSnd kerM F) ζ = opSnd kerM (dz 0 F) ζ := by
  sorry

theorem SndCompact.dzbar_zero_opSnd_kerM (hF : SndCompact F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    dzbar 0 (opSnd kerM F) ζ = opSnd kerM (dzbar 0 F) ζ := by
  sorry

theorem SndCompact.dz_zero_opSnd_tKer (hF : SndCompact F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    dz 0 (opSnd tKer F) ζ = opSnd tKer (dz 0 F) ζ := by
  sorry

theorem SndCompact.dzbar_zero_opSnd_kerTbar (hF : SndCompact F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    dzbar 0 (opSnd kerTbar F) ζ = opSnd kerTbar (dzbar 0 F) ζ := by
  sorry

theorem SndCompact.opSnd_kerM_dz_dzbar (hF : SndCompact F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    opSnd kerM (dz 1 (dzbar 1 F)) ζ = F ζ := by
  sorry

theorem SndCompact.opSnd_tKer_dzbar (hF : SndCompact F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    opSnd tKer (dzbar 1 F) ζ = 0 := by
  sorry

theorem SndCompact.opSnd_kerTbar_dz (hF : SndCompact F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    opSnd kerTbar (dz 1 F) ζ = 0 := by
  sorry

theorem SndCompact.dz_opSnd_kerM_dzbar (hF : SndCompact F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    dz 1 (opSnd kerM (dzbar 1 F)) ζ = F ζ - opSnd kerTbar (dzbar 1 F) ζ := by
  sorry

end opSnd

/-! ## M06 -/

theorem mem_bidisc {z : ℂ × ℂ} : z ∈ bidisc ↔ z.1 ∈ disc ∧ z.2 ∈ disc := Iff.rfl

/-- The coordinates of `ℂ²`, indexed by `Fin 2`. -/
def coord (l : Fin 2) (z : ℂ × ℂ) : ℂ := if l = 0 then z.1 else z.2

/-- `Θ = i ∑ H_jk dz_j ∧ dz̄_k σ`, with `H` positive semidefinite and bounded by `1`, and `σ` a
locally finite measure on the bidisc. -/
structure IsDensity (Θ : ClosedPositiveCurrent) (σ : Measure (ℂ × ℂ))
    (H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ) : Prop where
  measure_compl : σ (bidisc : Set (ℂ × ℂ))ᶜ = 0
  lt_top : ∀ K ⊆ (bidisc : Set (ℂ × ℂ)), IsCompact K → σ K < ⊤
  measurable : ∀ j k, Measurable (H j k)
  conj_symm : ∀ j k z, conj (H j k z) = H k j z
  diag_nonneg : ∀ j z, 0 ≤ H j j z
  norm_le_one : ∀ j k z, ‖H j k z‖ ≤ 1
  norm_sq_le : ∀ z, ‖H 0 1 z‖ ^ 2 ≤ ‖H 0 0 z‖ * ‖H 1 1 z‖
  coeff_eq : ∀ j k (φ : 𝓓(bidisc, ℂ)), Θ.coeff j k φ = ∫ z, φ z * H j k z ∂σ

variable {Θ : ClosedPositiveCurrent} {σ : Measure (ℂ × ℂ)} {H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ}

theorem ClosedPositiveCurrent.exists_density (Θ : ClosedPositiveCurrent) :
    ∃ (σ : Measure (ℂ × ℂ)) (H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ), IsDensity Θ σ H := by
  sorry

theorem IsDensity.sigmaFinite (h : IsDensity Θ σ H) : SigmaFinite σ := by
  sorry

theorem IsDensity.ae_mem (h : IsDensity Θ σ H) : ∀ᵐ z ∂σ, z ∈ bidisc := h.measure_compl

/-- `H_jj = |H_jj|`. -/
theorem IsDensity.diag_eq (h : IsDensity Θ σ H) (j : Fin 2) (z : ℂ × ℂ) :
    H j j z = (‖H j j z‖ : ℂ) := by
  sorry

theorem IsDensity.integral_dz_eq (h : IsDensity Θ σ H) {G : ℂ × ℂ → ℂ}
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G bidisc)
    {j k l : Fin 2} (h₁ : Integrable (fun ζ ↦ dz l G ζ * H j k ζ) σ)
    (h₂ : Integrable (fun ζ ↦ G ζ / rho (coord l ζ) * H j k ζ) σ)
    (h₃ : Integrable (fun ζ ↦ dz j G ζ * H l k ζ) σ)
    (h₄ : Integrable (fun ζ ↦ G ζ / rho (coord j ζ) * H l k ζ) σ) :
    ∫ ζ, dz l G ζ * H j k ζ ∂σ = ∫ ζ, dz j G ζ * H l k ζ ∂σ := by
  sorry

theorem IsDensity.integral_dzbar_eq (h : IsDensity Θ σ H) {G : ℂ × ℂ → ℂ}
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G bidisc)
    {j k l : Fin 2} (h₁ : Integrable (fun ζ ↦ dzbar l G ζ * H j k ζ) σ)
    (h₂ : Integrable (fun ζ ↦ G ζ / rho (coord l ζ) * H j k ζ) σ)
    (h₃ : Integrable (fun ζ ↦ dzbar k G ζ * H j l ζ) σ)
    (h₄ : Integrable (fun ζ ↦ G ζ / rho (coord k ζ) * H j l ζ) σ) :
    ∫ ζ, dzbar l G ζ * H j k ζ ∂σ = ∫ ζ, dzbar k G ζ * H j l ζ ∂σ := by
  sorry

/-! ## M07 -/

variable {κ₁ κ₂ : Kernel ℂ ℂ}

theorem IsSlicing.lintegral_left (hκ : IsSlicing Θ κ₁ κ₂) (h : IsDensity Θ σ H)
    {F : ℂ × ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ζ, F ζ * ‖H 0 0 ζ‖ₑ ∂σ = ∫⁻ w in disc, ∫⁻ ζ, F (ζ, w) ∂(κ₁ w) := by
  sorry

theorem IsSlicing.lintegral_right (hκ : IsSlicing Θ κ₁ κ₂) (h : IsDensity Θ σ H)
    {F : ℂ × ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ζ, F ζ * ‖H 1 1 ζ‖ₑ ∂σ = ∫⁻ w in disc, ∫⁻ ζ, F (w, ζ) ∂(κ₂ w) := by
  sorry

end ZB
