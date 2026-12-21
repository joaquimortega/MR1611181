/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.TestOperators.Basic
public import TauCeti.Analysis.Complex.Pompeiu.Newtonian

/-!
# The logarithmic part of the operator with kernel `m`

The operator `opFst kerL`, a convolution in the first variable. Smoothness and derivatives come from
the convolution, and the fundamental solution property from the Cauchy-Pompeiu formula of Tau Ceti.
-/

@[expose] public noncomputable section

open MeasureTheory Set Complex Filter
open scoped ENNReal ComplexConjugate ContDiff Topology Convolution

namespace ZB

/-- `z ↦ (1/π) log |z|²`. -/
def logKernel (z : ℂ) : ℝ := Real.log (‖z‖ ^ 2) / Real.pi

theorem logKernel_eq (z : ℂ) : logKernel z = -4 * TauCeti.planarNewtonianKernel z := by
  rw [logKernel, TauCeti.planarNewtonianKernel_def, Real.log_pow]
  field_simp
  norm_num

theorem locallyIntegrable_logKernel : LocallyIntegrable logKernel := by
  simp only [funext logKernel_eq]
  exact TauCeti.locallyIntegrable_planarNewtonianKernel.smul (-4 : ℝ)

theorem kerL_eq (ζ w : ℂ) : kerL ζ w = (logKernel (ζ - w) : ℂ) := rfl

/-! ## One variable -/

/-- The integral `∫ L(ζ - w) f(w) dm(w)` converges for `f` continuous with compact support. -/
theorem integrable_logKernel_mul {f : ℂ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    (ζ : ℂ) : Integrable fun w ↦ (logKernel (ζ - w) : ℂ) * f w := by
  have h := (hc.convolutionExists_right (μ := volume) (ContinuousLinearMap.lsmul ℝ ℝ)
    locallyIntegrable_logKernel hf ζ).integrable_swap
  simpa using h

/-- `∫ L(ζ - w) ∂f(w) dm(w) = (1/π) ∫ f(w) / (ζ - w) dm(w)` for real `f`. -/
theorem integral_logKernel_mul_dz₁_ofReal {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (ζ : ℂ) :
    ∫ w, (logKernel (ζ - w) : ℂ) * dz₁ (fun w ↦ (f w : ℂ)) w =
      (Real.pi : ℂ)⁻¹ * ∫ w, (ζ - w)⁻¹ * (f w : ℂ) := by
  sorry

/-- `∫ L(ζ - w) ∂f(w) dm(w) = (1/π) ∫ f(w) / (ζ - w) dm(w)`. -/
theorem integral_logKernel_mul_dz₁ {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (ζ : ℂ) :
    ∫ w, (logKernel (ζ - w) : ℂ) * dz₁ f w =
      (Real.pi : ℂ)⁻¹ * ∫ w, (ζ - w)⁻¹ * f w := by
  sorry

/-- `(1/π) ∫ ∂̄f(w) / (ζ - w) dm(w) = f(ζ)` (Cauchy-Pompeiu). -/
theorem integral_inv_mul_dzbar₁ {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (ζ : ℂ) : (Real.pi : ℂ)⁻¹ * ∫ w, (ζ - w)⁻¹ * dzbar₁ f w = f ζ := by
  have h := hc.two_pi_inv_smul_integral_sub_inv_smul_fderiv_apply_one_add_I_smul_apply_I
    (hf.of_le (by simp)) ζ
  rw [← h, smul_eq_mul, mul_inv, mul_comm (2 : ℂ)⁻¹, mul_assoc, ← integral_const_mul (2 : ℂ)⁻¹]
  congr 1
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  simp only [dzbar₁, smul_eq_mul]
  ring

/-! ## Two variables -/

/-- `opFst kerL F` as a convolution. -/
theorem opFst_kerL_eq {K : Set ℂ} {F : ℂ × ℂ → ℂ} (hF : SuppFst K F) (hKd : K ⊆ disc)
    {ζ : ℂ × ℂ} (hζ : ζ.2 ∈ disc) :
    opFst kerL F ζ =
      (logKernel ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun w ↦ F (w, ζ.2)) ζ.1 := by
  rw [opFst, setIntegral_disc_eq hF hKd hζ, convolution_eq_swap]
  simp [kerL_eq]

/-- (O1) for the logarithmic part. -/
theorem contDiffOn_opFst_kerL {F : ℂ × ℂ → ℂ} (hF : FstCompact F) :
    ContDiffOn ℝ ∞ (opFst kerL F) bidisc := by
  sorry

/-- The derivative of the logarithmic part falls on `F`. -/
theorem fderiv_opFst_kerL {K : Set ℂ} {F : ℂ × ℂ → ℂ} (hK : IsCompact K) (hKd : K ⊆ disc)
    (hF : SuppFst K F) {ζ : ℂ × ℂ} (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) (v : ℂ × ℂ) :
    fderiv ℝ (opFst kerL F) ζ v = ∫ w, kerL ζ.1 w * fderiv ℝ F (w, ζ.2) v ∧
      Integrable fun w ↦ kerL ζ.1 w * fderiv ℝ F (w, ζ.2) v := by
  sorry

/-- The logarithmic part commutes with all the derivatives. -/
theorem dz_opFst_kerL {F : ℂ × ℂ → ℂ} (hF : FstCompact F) (j : Fin 2) {ζ : ℂ × ℂ}
    (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) :
    dz j (opFst kerL F) ζ = opFst kerL (dz j F) ζ ∧
      dzbar j (opFst kerL F) ζ = opFst kerL (dzbar j F) ζ := by
  obtain ⟨K, hKd, hK, hF⟩ := hF
  have h1 := fderiv_opFst_kerL hK hKd hF hζ (dir j)
  have h2 := fderiv_opFst_kerL hK hKd hF hζ (I • dir j)
  constructor
  · rw [dz, h1.1, h2.1, ← integral_const_mul, ← integral_sub h1.2 (h2.2.const_mul I),
      ← integral_div, opFst, setIntegral_disc_eq (hF.dz hK.isClosed j) hKd hζ.2]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    simp only [dz]
    ring
  · rw [dzbar, h1.1, h2.1, ← integral_const_mul, ← integral_add h1.2 (h2.2.const_mul I),
      ← integral_div, opFst, setIntegral_disc_eq (hF.dzbar hK.isClosed j) hKd hζ.2]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    simp only [dzbar]
    ring

/-- The slice of `∂₀F` is the derivative of the slice, on `ℂ × D`. -/
theorem SuppFst.dz_eq_slice {K : Set ℂ} {F : ℂ × ℂ → ℂ} (hF : SuppFst K F) (hK : IsClosed K)
    (hKd : K ⊆ disc) {ζ₂ : ℂ} (hζ : ζ₂ ∈ disc) (w : ℂ) :
    ZB.dz 0 F (w, ζ₂) = dz₁ (fun w ↦ F (w, ζ₂)) w ∧
      ZB.dzbar 0 F (w, ζ₂) = dzbar₁ (fun w ↦ F (w, ζ₂)) w := by
  have h : DifferentiableAt ℝ F (w, ζ₂) := ((hF.contDiffOn_univ hK hKd).contDiffAt
    ((isOpen_univ.prod isOpen_disc).mem_nhds (mk_mem_prod (mem_univ w) hζ))).differentiableAt
      (by simp)
  exact ⟨dz_zero_eq_slice h, dzbar_zero_eq_slice h⟩

/-- `L ∂₀F = (1/π) ∫ F(w, ζ₂) / (ζ₁ - w) dm(w)`. -/
theorem opFst_kerL_dz {F : ℂ × ℂ → ℂ} (hF : FstCompact F) {ζ : ℂ × ℂ} (hζ : ζ.2 ∈ disc) :
    opFst kerL (dz 0 F) ζ = ∫ w in disc, (Real.pi : ℂ)⁻¹ * (ζ.1 - w)⁻¹ * F (w, ζ.2) := by
  obtain ⟨K, hKd, hK, hF⟩ := hF
  rw [opFst, setIntegral_disc_eq (hF.dz hK.isClosed 0) hKd hζ, setIntegral_disc_eq hF hKd hζ]
  simp only [(hF.dz_eq_slice hK.isClosed hKd hζ _).1, kerL_eq, mul_assoc, integral_const_mul]
  exact integral_logKernel_mul_dz₁ (hF.contDiff_slice hK.isClosed hKd hζ)
    (hF.hasCompactSupport_slice hK hζ) ζ.1

/-- `L ∂₀∂̄₀F = F`. -/
theorem opFst_kerL_dz_dzbar {F : ℂ × ℂ → ℂ} (hF : FstCompact F) {ζ : ℂ × ℂ} (hζ : ζ.2 ∈ disc) :
    opFst kerL (dz 0 (dzbar 0 F)) ζ = F ζ := by
  rw [opFst_kerL_dz (hF.dzbar 0) hζ]
  obtain ⟨K, hKd, hK, hF⟩ := hF
  rw [setIntegral_disc_eq (hF.dzbar hK.isClosed 0) hKd hζ]
  simp only [(hF.dz_eq_slice hK.isClosed hKd hζ _).2, mul_assoc, integral_const_mul]
  exact integral_inv_mul_dzbar₁ (hF.contDiff_slice hK.isClosed hKd hζ)
    (hF.hasCompactSupport_slice hK hζ) ζ.1

end ZB
