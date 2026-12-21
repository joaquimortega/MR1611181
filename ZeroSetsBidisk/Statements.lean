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

/-- **Proposition 2.2** (Luecking), for the function `ϰ_ε(z) = θ₁₁(D_{z₁}(ε), z₂)`. -/
theorem proposition22 {κ : Kernel ℂ ℂ} (hκ : IsSliceKernel κ) {p : ℝ} (hp : 1 ≤ p) {δ ε : ℝ}
    (hδ : 0 < δ) (hδε : δ < ε) (hε : ε < 1) :
    ∫⁻ z in (bidisc : Set (ℂ × ℂ)), κ z.2 (pdisc δ z.1) ^ p < ∞ ↔
      ∫⁻ z in (bidisc : Set (ℂ × ℂ)), κ z.2 (pdisc ε z.1) ^ p < ∞ := by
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

/-- **Lemma 2.6** (Schur). -/
theorem lemma26 {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {K : X → X → ℝ≥0∞}
    (hK : Measurable (Function.uncurry K)) {p q : ℝ} (hpq : p.HolderConjugate q) {C : ℝ≥0∞}
    {h : X → ℝ≥0∞} (hh : Measurable h) (hh0 : ∀ x, h x ≠ 0) (hh1 : ∀ x, h x ≠ ∞)
    (h₁ : ∀ᵐ x ∂μ, ∫⁻ y, K x y * h y ^ q ∂μ ≤ C * h x ^ q)
    (h₂ : ∀ᵐ y ∂μ, ∫⁻ x, K x y * h x ^ p ∂μ ≤ C * h y ^ p) {f : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) :
    ∫⁻ x, (∫⁻ y, K x y * f y ∂μ) ^ p ∂μ ≤ C ^ p * ∫⁻ x, f x ^ p ∂μ := by
  sorry

/-- **Lemma 2.8**, for `1 < p`. -/
theorem lemma28 {μ : Measure (ℂ × ℂ)} {p : ℝ} (hp : 1 < p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hμ : ∫⁻ z in (bidisc : Set (ℂ × ℂ)), (μ (pdisc ε z.1 ×ˢ pdisc ε z.2) /
      volume (pdisc ε z.1 ×ˢ pdisc ε z.2)) ^ p < ∞) :
    ∫⁻ z in (bidisc : Set (ℂ × ℂ)), (∫⁻ ζ in (bidisc : Set (ℂ × ℂ)),
      ENNReal.ofReal ((1 + Real.log (‖1 - conj ζ.2 * z.2‖ ^ 2 / ‖ζ.2 - z.2‖ ^ 2)) /
        (‖1 - conj ζ.1 * z.1‖ ^ 2 * ‖1 - conj ζ.2 * z.2‖ ^ 2)) ∂μ) ^ p < ∞ := by
  sorry

end ZB
