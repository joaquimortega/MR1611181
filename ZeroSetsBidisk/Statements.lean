/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.Defs

/-! Pinned main statements (scaffold). Each one moves to its module file. -/

public noncomputable section

open MeasureTheory Metric Set ProbabilityTheory
open scoped ENNReal ComplexConjugate Distributions

namespace ZB

/-- The slices `θ₁₁(·, z₂)` and `θ₂₂(z₁, ·)` exist. -/
theorem exists_isSlicing (Θ : ClosedPositiveCurrent) : ∃ κ₁ κ₂ : Kernel ℂ ℂ, IsSlicing Θ κ₁ κ₂ := by
  sorry

/-- The slices are unique up to null sets. -/
theorem IsSlicing.ae_eq {Θ : ClosedPositiveCurrent} {κ₁ κ₂ κ₁' κ₂' : Kernel ℂ ℂ}
    (h : IsSlicing Θ κ₁ κ₂) (h' : IsSlicing Θ κ₁' κ₂') :
    (∀ᵐ w ∂volume.restrict disc, κ₁ w = κ₁' w) ∧ ∀ᵐ w ∂volume.restrict disc, κ₂ w = κ₂' w := by
  sorry

/-- **Theorem 2.1.** -/
theorem theorem21 {Θ : ClosedPositiveCurrent} {κ₁ κ₂ : Kernel ℂ ℂ} (hκ : IsSlicing Θ κ₁ κ₂)
    {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∃ u : ℂ × ℂ → ℝ, IsSolution Θ u ∧ MemLp u (ENNReal.ofReal p) (volume.restrict bidisc)) ↔
      ∫⁻ z in (bidisc : Set (ℂ × ℂ)), sliceMass κ₁ κ₂ ε z ^ p < ∞ := by
  sorry

/-- The norm estimate in the necessity part of Theorem 2.1 (§2.2). -/
theorem necessity {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, ∀ (Θ : ClosedPositiveCurrent) (κ₁ κ₂ : Kernel ℂ ℂ), IsSlicing Θ κ₁ κ₂ →
      ∀ u : ℂ × ℂ → ℝ, IsSolution Θ u →
        eLpNorm (sliceMass κ₁ κ₂ ε) (ENNReal.ofReal p) (volume.restrict bidisc) ≤
          ENNReal.ofReal C * eLpNorm u (ENNReal.ofReal p) (volume.restrict bidisc) := by
  sorry

/-- The norm estimate in the sufficiency part of Theorem 2.1 (§2.3). -/
theorem sufficiency {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, ∀ (Θ : ClosedPositiveCurrent) (κ₁ κ₂ : Kernel ℂ ℂ), IsSlicing Θ κ₁ κ₂ →
      ∫⁻ z in (bidisc : Set (ℂ × ℂ)), sliceMass κ₁ κ₂ ε z ^ p < ∞ →
        ∃ u : ℂ × ℂ → ℝ, IsSolution Θ u ∧
          eLpNorm u (ENNReal.ofReal p) (volume.restrict bidisc) ≤
            ENNReal.ofReal C *
              eLpNorm (sliceMass κ₁ κ₂ ε) (ENNReal.ofReal p) (volume.restrict bidisc) := by
  sorry

/-- **Corollary 2.3.** -/
theorem corollary23 {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h bidisc) (h0 : ∃ z ∈ bidisc, h z ≠ 0)
    {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∃ f : ℂ × ℂ → ℂ, SameZeros f h ∧
      MemLp (fun z ↦ Real.log ‖f z‖) (ENNReal.ofReal p) (volume.restrict bidisc)) ↔
      ∫⁻ z in (bidisc : Set (ℂ × ℂ)), crossCount h ε z ^ p < ∞ := by
  sorry

/-- **Theorem 2.4** (Charpentier). -/
theorem theorem24 {Θ : ClosedPositiveCurrent} {κ₁ κ₂ : Kernel ℂ ℂ} (hκ : IsSlicing Θ κ₁ κ₂) :
    (∃ u : ℂ × ℂ → ℝ, IsSolution Θ u ∧ IntegrableOn u bidisc) ↔
      (∫⁻ z₂ in disc, ∫⁻ ζ, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂(κ₁ z₂)) +
        ∫⁻ z₁ in disc, ∫⁻ ζ, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂(κ₂ z₁) < ∞ := by
  sorry

end ZB
