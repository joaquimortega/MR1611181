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
open scoped ENNReal NNReal ComplexConjugate Distributions

namespace ZB

/-! ## M01 -/

theorem mem_pdisc_comm {ε : ℝ} {ζ z : ℂ} (hζ : ζ ∈ disc) (hz : z ∈ disc) :
    ζ ∈ pdisc ε z ↔ z ∈ pdisc ε ζ := by
  sorry

theorem volume_pdisc_le {ε : ℝ} (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ z ∈ disc, volume (pdisc ε z) ≤ C * ENNReal.ofReal (rho z ^ 2) := by
  sorry

theorem volume_pdisc_ge {ε : ℝ} (hε0 : 0 < ε) :
    ∃ C : ℝ≥0, ∀ z ∈ disc, ENNReal.ofReal (rho z ^ 2) ≤ C * volume (pdisc ε z) := by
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
def mKerC (ζ z : ℂ) : ℂ := (mKer ζ z : ℂ)

/-- `h` as a complex kernel. -/
def hKerC (ζ z : ℂ) : ℂ := (hKer ζ z : ℂ)

/-- The conjugate of `t`. -/
def tbarKer (ζ z : ℂ) : ℂ := conj (tKer ζ z)

/-- `F` is smooth on the bidisc, with support in `K × D`, `K ⊆ D` compact. -/
structure FstCompact (F : ℂ × ℂ → ℂ) : Prop where
  contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) F bidisc
  exists_compact : ∃ K ⊆ disc, IsCompact K ∧ ∀ w ∉ K, ∀ ζ, F (w, ζ) = 0

/-- `F` is smooth on the bidisc, with support in `D × K`, `K ⊆ D` compact. -/
structure SndCompact (F : ℂ × ℂ → ℂ) : Prop where
  contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) F bidisc
  exists_compact : ∃ K ⊆ disc, IsCompact K ∧ ∀ w ∉ K, ∀ ζ, F (ζ, w) = 0

section opFst

variable {F : ℂ × ℂ → ℂ}

theorem FstCompact.contDiffOn_opFst_mKerC (hF : FstCompact F) :
    ContDiffOn ℝ (⊤ : ℕ∞) (opFst mKerC F) bidisc := by
  sorry

theorem FstCompact.contDiffOn_opFst_tKer (hF : FstCompact F) :
    ContDiffOn ℝ (⊤ : ℕ∞) (opFst tKer F) bidisc := by
  sorry

theorem FstCompact.contDiffOn_opFst_hKerC (hF : FstCompact F) :
    ContDiffOn ℝ (⊤ : ℕ∞) (opFst hKerC F) bidisc := by
  sorry

theorem FstCompact.dz_one_opFst_mKerC (hF : FstCompact F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    dz 1 (opFst mKerC F) ζ = opFst mKerC (dz 1 F) ζ := by
  sorry

theorem FstCompact.dzbar_one_opFst_mKerC (hF : FstCompact F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    dzbar 1 (opFst mKerC F) ζ = opFst mKerC (dzbar 1 F) ζ := by
  sorry

theorem FstCompact.dz_one_opFst_tKer (hF : FstCompact F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    dz 1 (opFst tKer F) ζ = opFst tKer (dz 1 F) ζ := by
  sorry

/-- (O3), first part. -/
theorem FstCompact.dz_dzbar_opFst_mKerC (hF : FstCompact F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    dz 0 (dzbar 0 (opFst mKerC F)) ζ = F ζ - opFst hKerC F ζ := by
  sorry

/-- (O3), second part. -/
theorem FstCompact.opFst_mKerC_dz_dzbar (hF : FstCompact F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    opFst mKerC (dz 0 (dzbar 0 F)) ζ = F ζ := by
  sorry

/-- (O3), third part. -/
theorem FstCompact.opFst_hKerC_dz_dzbar (hF : FstCompact F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    opFst hKerC (dz 0 (dzbar 0 F)) ζ = 0 := by
  sorry

/-- (O4), first part. -/
theorem FstCompact.opFst_hKerC_dz (hF : FstCompact F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    opFst hKerC (dz 0 F) ζ = dz 0 (opFst tKer (dz 0 F)) ζ := by
  sorry

/-- (O4), second part. -/
theorem FstCompact.opFst_tKer_dzbar (hF : FstCompact F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    opFst tKer (dzbar 0 F) ζ = 0 := by
  sorry

/-- (O4), third part. -/
theorem FstCompact.opFst_tbarKer_dz (hF : FstCompact F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    opFst tbarKer (dz 0 F) ζ = 0 := by
  sorry

/-- (O4), fourth part. -/
theorem FstCompact.dzbar_opFst_mKerC_dz (hF : FstCompact F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    dzbar 0 (opFst mKerC (dz 0 F)) ζ = F ζ - opFst tKer (dz 0 F) ζ := by
  sorry

/-- (O2) for `∂₀ M F`; the rate `ρ` is enough (`ρ²` is true). -/
theorem exists_norm_dz_opFst_mKerC_le (φ : 𝓓(bidisc, ℂ)) :
    ∃ C : ℝ≥0, ∀ ζ ∈ bidisc, ‖dz 0 (opFst mKerC φ) ζ‖ ≤ C * rho ζ.1 := by
  sorry

end opFst

section opSnd

variable {F : ℂ × ℂ → ℂ}

theorem SndCompact.contDiffOn_opSnd_mKerC (hF : SndCompact F) :
    ContDiffOn ℝ (⊤ : ℕ∞) (opSnd mKerC F) bidisc := by
  sorry

theorem SndCompact.contDiffOn_opSnd_tKer (hF : SndCompact F) :
    ContDiffOn ℝ (⊤ : ℕ∞) (opSnd tKer F) bidisc := by
  sorry

theorem SndCompact.contDiffOn_opSnd_tbarKer (hF : SndCompact F) :
    ContDiffOn ℝ (⊤ : ℕ∞) (opSnd tbarKer F) bidisc := by
  sorry

theorem SndCompact.dz_zero_opSnd_mKerC (hF : SndCompact F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    dz 0 (opSnd mKerC F) ζ = opSnd mKerC (dz 0 F) ζ := by
  sorry

theorem SndCompact.dzbar_zero_opSnd_mKerC (hF : SndCompact F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    dzbar 0 (opSnd mKerC F) ζ = opSnd mKerC (dzbar 0 F) ζ := by
  sorry

theorem SndCompact.dz_zero_opSnd_tKer (hF : SndCompact F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    dz 0 (opSnd tKer F) ζ = opSnd tKer (dz 0 F) ζ := by
  sorry

theorem SndCompact.dzbar_zero_opSnd_tbarKer (hF : SndCompact F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    dzbar 0 (opSnd tbarKer F) ζ = opSnd tbarKer (dzbar 0 F) ζ := by
  sorry

theorem SndCompact.opSnd_mKerC_dz_dzbar (hF : SndCompact F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    opSnd mKerC (dz 1 (dzbar 1 F)) ζ = F ζ := by
  sorry

theorem SndCompact.opSnd_tKer_dzbar (hF : SndCompact F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    opSnd tKer (dzbar 1 F) ζ = 0 := by
  sorry

theorem SndCompact.opSnd_tbarKer_dz (hF : SndCompact F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    opSnd tbarKer (dz 1 F) ζ = 0 := by
  sorry

theorem SndCompact.dz_opSnd_mKerC_dzbar (hF : SndCompact F) {ζ : ℂ × ℂ} (hζ : ζ ∈ bidisc) :
    dz 1 (opSnd mKerC (dzbar 1 F)) ζ = F ζ - opSnd tbarKer (dzbar 1 F) ζ := by
  sorry

end opSnd

/-! ## M06 -/

/-- `ρ(ζ_l)`. -/
def rhoAt (l : Fin 2) (ζ : ℂ × ℂ) : ℝ := if l = 0 then rho ζ.1 else rho ζ.2

/-- `Θ_jk = H_jk σ` with `σ` locally finite on the bidisc and `H` measurable, positive semidefinite
and bounded by one. -/
structure IsDensity (Θ : ClosedPositiveCurrent) (σ : Measure (ℂ × ℂ))
    (H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ) : Prop where
  measure_compl : σ (bidisc : Set (ℂ × ℂ))ᶜ = 0
  lt_top : ∀ K ⊆ (bidisc : Set (ℂ × ℂ)), IsCompact K → σ K < ∞
  measurable : ∀ j k, Measurable (H j k)
  norm_le : ∀ j k ζ, ‖H j k ζ‖ ≤ 1
  conj_eq : ∀ j k ζ, conj (H j k ζ) = H k j ζ
  nonneg_diag : ∀ j ζ, 0 ≤ (H j j ζ).re
  norm_sq_le : ∀ ζ, ‖H 0 1 ζ‖ ^ 2 ≤ (H 0 0 ζ).re * (H 1 1 ζ).re
  coeff_eq : ∀ j k (φ : 𝓓(bidisc, ℂ)), Θ.coeff j k φ = ∫ ζ, φ ζ * H j k ζ ∂σ

variable {Θ : ClosedPositiveCurrent} {σ : Measure (ℂ × ℂ)} {H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ}

theorem ClosedPositiveCurrent.exists_density (Θ : ClosedPositiveCurrent) :
    ∃ (σ : Measure (ℂ × ℂ)) (H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ), IsDensity Θ σ H := by
  sorry

theorem IsDensity.integral_dz_eq (h : IsDensity Θ σ H) (j k l : Fin 2) {G : ℂ × ℂ → ℂ}
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G bidisc) (h₁ : Integrable (fun ζ ↦ dz l G ζ * H j k ζ) σ)
    (h₂ : Integrable (fun ζ ↦ G ζ / rhoAt l ζ * H j k ζ) σ)
    (h₃ : Integrable (fun ζ ↦ dz j G ζ * H l k ζ) σ)
    (h₄ : Integrable (fun ζ ↦ G ζ / rhoAt j ζ * H l k ζ) σ) :
    ∫ ζ, dz l G ζ * H j k ζ ∂σ = ∫ ζ, dz j G ζ * H l k ζ ∂σ := by
  sorry

theorem IsDensity.integral_dzbar_eq (h : IsDensity Θ σ H) (j k l : Fin 2) {G : ℂ × ℂ → ℂ}
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G bidisc) (h₁ : Integrable (fun ζ ↦ dzbar l G ζ * H j k ζ) σ)
    (h₂ : Integrable (fun ζ ↦ G ζ / rhoAt l ζ * H j k ζ) σ)
    (h₃ : Integrable (fun ζ ↦ dzbar k G ζ * H j l ζ) σ)
    (h₄ : Integrable (fun ζ ↦ G ζ / rhoAt k ζ * H j l ζ) σ) :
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
