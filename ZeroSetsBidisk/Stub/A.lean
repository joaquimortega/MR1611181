/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.KernelDefs

/-! Interface of M04 (used by `Potentials.lean`) and of M06, M07 (used by `PaperLemmas.lean`);
temporary, removed at integration. -/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal ComplexConjugate ComplexOrder Distributions

namespace ZB

/-- (K3) for `m`, as stated by the author of M04 (`Kernels.lean`). -/
theorem abs_mKer_le {ζ z : ℂ} (hζ : ζ ∈ disc) (hz : z ∈ disc) :
    |mKer ζ z| ≤ 5 * (rho ζ ^ 3 / ‖1 - conj ζ * z‖ ^ 3) *
      (1 + Real.log (‖1 - conj ζ * z‖ ^ 2 / ‖ζ - z‖ ^ 2)) := by
  sorry

/-- M06, copied from `Currents/Density.lean`. -/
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
  {κ₁ κ₂ : Kernel ℂ ℂ}

/-- M06, copied from `Currents/Density.lean`. -/
theorem IsDensity.sigmaFinite (h : IsDensity Θ σ H) : SigmaFinite σ := by
  sorry

/-- M07. -/
theorem IsSlicing.lintegral_left (hκ : IsSlicing Θ κ₁ κ₂) (h : IsDensity Θ σ H)
    {F : ℂ × ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ζ, F ζ * ‖H 0 0 ζ‖ₑ ∂σ = ∫⁻ w in disc, ∫⁻ ζ, F (ζ, w) ∂(κ₁ w) := by
  sorry

/-- M07. -/
theorem IsSlicing.lintegral_right (hκ : IsSlicing Θ κ₁ κ₂) (h : IsDensity Θ σ H)
    {F : ℂ × ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ζ, F ζ * ‖H 1 1 ζ‖ₑ ∂σ = ∫⁻ w in disc, ∫⁻ ζ, F (w, ζ) ∂(κ₂ w) := by
  sorry

end ZB
