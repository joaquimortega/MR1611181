/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.TestOperators.Identities

/-!
# Operators on test functions: decay at the boundary (O2)

For a compact set `K ⊆ D` there is a constant `C` such that, for all `F` smooth on the bidisc and
supported in `K × D`, and at every point `ζ` of the bidisc, the functions `M F`, `T F`, `H F` and
their derivatives in `ζ₁` are bounded by `C` times a power of `ρ(ζ₁)` times
`sup_w |F(w, ζ₂)|` (`ZB.HasDecay`, `ZB.exists_hasDecay`). No derivative of `F` enters. The last
section applies this to the function `G = T₀ ∂₀ M₁ ∂̄₁φ` of the proof of sufficiency.
-/

@[expose] public noncomputable section

open MeasureTheory Set Complex Filter
open scoped ENNReal NNReal ComplexConjugate ContDiff Topology Distributions

namespace ZB

/-! ## A weakly singular integral -/

theorem integrableOn_inv_norm (r : ℝ) : IntegrableOn (fun z : ℂ ↦ ‖z‖⁻¹) (Metric.ball 0 r) := by
  have h := (Complex.locallyIntegrable_inv.integrableOn_isCompact
    (isCompact_closedBall (0 : ℂ) r)).norm
  simp only [norm_inv] at h
  exact IntegrableOn.mono_set h Metric.ball_subset_closedBall

/-- `∫_D |z - w|⁻¹ dm(w)` is bounded for `z ∈ D`. -/
theorem exists_integral_inv_norm_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ disc,
    IntegrableOn (fun w ↦ ‖z - w‖⁻¹) disc ∧ ∫ w in disc, ‖z - w‖⁻¹ ≤ C := by
  set g : ℂ → ℝ := (Metric.ball (0 : ℂ) 2).indicator fun z ↦ ‖z‖⁻¹
  have hgi : Integrable g := (integrableOn_inv_norm 2).integrable_indicator measurableSet_ball
  have hg0 (w : ℂ) : 0 ≤ g w := indicator_nonneg (fun _ _ ↦ by positivity) w
  refine ⟨∫ z, g z, integral_nonneg hg0, fun z hz ↦ ?_⟩
  have h1 : Integrable fun w ↦ g (z - w) := hgi.comp_sub_left z
  have h2 (w : ℂ) (hw : w ∈ disc) : g (z - w) = ‖z - w‖⁻¹ := by
    refine indicator_of_mem ?_ _
    rw [mem_ball_zero_iff]
    linarith [norm_sub_le z w, mem_disc.1 hz, mem_disc.1 hw]
  have h3 : ∫ w in disc, ‖z - w‖⁻¹ = ∫ w in disc, g (z - w) :=
    setIntegral_congr_fun isOpen_disc.measurableSet fun w hw ↦ (h2 w hw).symm
  refine ⟨h1.integrableOn.congr_fun h2 isOpen_disc.measurableSet, ?_⟩
  rw [h3, ← integral_sub_left_eq_self g volume z]
  exact setIntegral_le_integral h1 (.of_forall fun w ↦ hg0 _)

/-- The estimate used for all the kernels: a kernel bounded by `P (1 + |z - w|⁻¹)` on `K` maps a
function bounded by `A` and supported in `K` to a number of size `C P A`. -/
theorem exists_norm_integral_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Set ℂ) (z : ℂ) (κ f : ℂ → ℂ) (P A : ℝ),
    z ∈ disc → 0 ≤ P → (∀ w ∈ K, w ∈ disc → ‖κ w‖ ≤ P * (1 + ‖z - w‖⁻¹)) →
      (∀ w ∈ disc, ‖f w‖ ≤ A) → (∀ w ∉ K, f w = 0) →
        ‖∫ w in disc, κ w * f w‖ ≤ C * P * A := by
  obtain ⟨C, hC, h⟩ := exists_integral_inv_norm_le
  refine ⟨volume.real disc + C, by positivity, fun K z κ f P A hz hP hκ hf h0 ↦ ?_⟩
  have hA : 0 ≤ A := (norm_nonneg _).trans (hf 0 (by simp [disc]))
  have hfin : volume disc ≠ ⊤ := measure_ball_lt_top.ne
  have hc : IntegrableOn (fun _ : ℂ ↦ (1 : ℝ)) disc := integrableOn_const hfin
  have hb : IntegrableOn (fun w ↦ P * A * (1 + ‖z - w‖⁻¹)) disc :=
    (hc.add (h z hz).1).const_mul (P * A)
  have h1 : ‖∫ w in disc, κ w * f w‖ ≤ ∫ w in disc, P * A * (1 + ‖z - w‖⁻¹) := by
    refine norm_integral_le_of_norm_le hb ?_
    filter_upwards [ae_restrict_mem isOpen_disc.measurableSet] with w hw
    by_cases hwK : w ∈ K
    · rw [norm_mul]
      calc _ ≤ P * (1 + ‖z - w‖⁻¹) * A :=
            mul_le_mul (hκ w hwK hw) (hf w hw) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [h0 w hwK, mul_zero, norm_zero]; positivity
  refine h1.trans ?_
  rw [integral_const_mul, integral_add hc (h z hz).1]
  have h2 : ∫ _ in disc, (1 : ℝ) = volume.real disc := by simp
  rw [h2]
  calc _ ≤ P * A * (volume.real disc + C) := by gcongr; exact (h z hz).2
    _ = _ := by ring

/-! ## The kernels on a compact subset of the disc -/

/-- The kernel of `∂₀ M`: `∂_ζ m = ρ² u² / (π (ζ - w)) - t̄`. -/
def dzM (ζ w : ℂ) : ℂ := rho ζ ^ 2 / Real.pi * uKer ζ w ^ 2 * (ζ - w)⁻¹ - kerTbar ζ w

/-- The kernel `∂̄_ζ t`. -/
def dzbarT (ζ w : ℂ) : ℂ :=
  2 * rho ζ * ζ / Real.pi * w * (uKer ζ w + uKer ζ w ^ 2 + uKer ζ w ^ 3) -
    rho ζ ^ 2 / Real.pi * w ^ 2 * (uKer ζ w ^ 2 + 2 * uKer ζ w ^ 3 + 3 * uKer ζ w ^ 4)

/-- Derivatives of `M F` as integrals: the derivative falls on the kernel. -/
theorem dz_zero_opFst_kerM_eq {F : ℂ × ℂ → ℂ} {ζ : ℂ × ℂ} (hF : FstCompact F)
    (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) : dz 0 (opFst kerM F) ζ = opFst dzM F ζ := by
  have h1 : Integrable (fun w ↦ (Real.pi : ℂ)⁻¹ * (ζ.1 - w)⁻¹ * F (w, ζ.2))
      (volume.restrict disc) := by
    obtain ⟨K, hKd, hK, hF⟩ := hF
    have h := ((hF.hasCompactSupport_slice hK hζ.2).convolutionExists_right (μ := volume)
      (ContinuousLinearMap.lsmul ℝ ℂ) Complex.locallyIntegrable_inv
      (hF.contDiff_slice hK.isClosed hKd hζ.2).continuous ζ.1).integrable_swap
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] at h
    simpa only [mul_assoc] using (h.const_mul (Real.pi : ℂ)⁻¹).restrict
  rw [(dz_zero_opFst_kerM hF hζ).1, opFst_kerL_dz hF hζ.2, opFst, opFst,
    ← integral_add h1 (integrable_opFst_of_smooth contDiffOn_dzS hF hζ)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem isOpen_disc.measurableSet,
    ae_restrict_of_ae (Measure.ae_ne volume ζ.1)] with w hw hne
  rw [← add_mul, add_comm, dzS_add_inv hζ.1 hw hne.symm, dzM]

theorem dzbar_zero_opFst_kerM_eq {F : ℂ × ℂ → ℂ} {ζ : ℂ × ℂ} (hF : FstCompact F)
    (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) :
    dzbar 0 (opFst kerM F) ζ = opFst (fun ζ w ↦ conj (dzM ζ w)) F ζ := by
  have h := dz_zero_opFst_kerM_eq hF.star hζ
  have h1 : opFst kerM (fun ζ ↦ conj (F ζ)) = fun ζ ↦ conj (opFst kerM F ζ) :=
    funext fun ζ ↦ (conj_opFst_kerM F ζ).symm
  rw [h1, dz_conj] at h
  rw [← conj_conj (dzbar 0 _ ζ), h, conj_opFst]
  simp only [conj_conj]

theorem dzbar_zero_opFst_tKer {F : ℂ × ℂ → ℂ} {ζ : ℂ × ℂ} (hF : FstCompact F)
    (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) : dzbar 0 (opFst tKer F) ζ = opFst dzbarT F ζ :=
  (dz_zero_opFst_of_smooth (b := dzbarT) contDiffOn_tKer hF
    (fun _ hz _ hw ↦ hasWirtAt_tKer_fst hz hw) hζ).2

/-- Bounds of all the kernels for `w` in a compact subset of the disc. -/
structure KernelBounds (K : Set ℂ) (C : ℝ) : Prop where
  /-- `|m| ≤ C ρ³ (1 + |ζ - w|⁻¹)`. -/
  kerM : ∀ ζ ∈ disc, ∀ w ∈ K, ‖kerM ζ w‖ ≤ C * rho ζ ^ 3 * (1 + ‖ζ - w‖⁻¹)
  /-- `|∂_ζ m| ≤ C ρ² (1 + |ζ - w|⁻¹)`. -/
  dzM : ∀ ζ ∈ disc, ∀ w ∈ K, ‖dzM ζ w‖ ≤ C * rho ζ ^ 2 * (1 + ‖ζ - w‖⁻¹)
  /-- `|h| ≤ C ρ`. -/
  kerH : ∀ ζ ∈ disc, ∀ w ∈ K, ‖kerH ζ w‖ ≤ C * rho ζ
  /-- `|q| ≤ C ρ`. -/
  qKer : ∀ ζ ∈ disc, ∀ w ∈ K, ‖qKer ζ w‖ ≤ C * rho ζ
  /-- `|t| ≤ C ρ²`. -/
  tKer : ∀ ζ ∈ disc, ∀ w ∈ K, ‖tKer ζ w‖ ≤ C * rho ζ ^ 2
  /-- `|∂̄_ζ t| ≤ C ρ`. -/
  dzbarT : ∀ ζ ∈ disc, ∀ w ∈ K, ‖dzbarT ζ w‖ ≤ C * rho ζ

/-- `1 + log (d² / r²) ≤ 4 (1 + 1/r)` for `0 < d ≤ 2`; also for `r = 0`, with the conventions of
Lean. -/
theorem one_add_log_le {d r : ℝ} (hd : 0 < d) (hd2 : d ≤ 2) (hr : 0 ≤ r) :
    1 + Real.log (d ^ 2 / r ^ 2) ≤ 4 * (1 + r⁻¹) := by
  rcases hr.eq_or_lt with rfl | hr
  · norm_num
  have h1 := Real.log_le_self (show 0 ≤ d / r by positivity)
  have h2 : d / r ≤ 2 * r⁻¹ := by rw [div_eq_mul_inv]; gcongr
  rw [← div_pow, Real.log_pow]
  push_cast
  linarith

theorem exists_kernelBounds {K : Set ℂ} (hK : IsCompact K) (hKd : K ⊆ disc) :
    ∃ C, 0 ≤ C ∧ KernelBounds K C := by
  obtain ⟨B, hB1, hB⟩ := exists_norm_uKer_le hK hKd
  have hB2 : B ^ 2 ≤ B ^ 4 := pow_le_pow_right₀ hB1 (by norm_num)
  have hB3 : B ^ 3 ≤ B ^ 4 := pow_le_pow_right₀ hB1 (by norm_num)
  have hB4 : B ≤ B ^ 4 := le_self_pow₀ hB1 (by norm_num)
  have hB40 : 0 ≤ B ^ 4 := by positivity
  have hd3 {ζ w : ℂ} (hζ : ζ ∈ disc) (hw : w ∈ K) (x : ℝ) (hx : 0 ≤ x) :
      x / ‖1 - conj ζ * w‖ ^ 3 ≤ x * B ^ 4 := by
    rw [div_eq_mul_inv, ← inv_pow, ← norm_uKer]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) (hB ζ hζ w hw) 3).trans
      hB3) hx
  have hpi : ‖(Real.pi : ℂ)‖ = Real.pi := by
    rw [norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hpi1 : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have hrn {ζ : ℂ} (hζ : ζ ∈ disc) : ‖(rho ζ : ℂ)‖ = rho ζ := by
    rw [norm_real, Real.norm_of_nonneg (rho_pos hζ).le]
  have ht {ζ w : ℂ} (hζ : ζ ∈ disc) (hw : w ∈ K) : ‖tKer ζ w‖ ≤ 3 * (rho ζ ^ 2 * B ^ 4) :=
    (norm_tKer_le hζ (hKd hw)).trans (by gcongr; exact hd3 hζ hw _ (by positivity))
  refine ⟨20 * B ^ 4, by positivity, ⟨fun ζ hζ w hw ↦ ?_, fun ζ hζ w hw ↦ ?_, fun ζ hζ w hw ↦ ?_,
    fun ζ hζ w hw ↦ ?_, fun ζ hζ w hw ↦ ?_, fun ζ hζ w hw ↦ ?_⟩⟩
  · have hr := rho_pos hζ
    have h1 := one_add_log_le (norm_pos_iff.2 (one_sub_ne_zero hζ (hKd hw)))
      (norm_one_sub_le_two hζ (hKd hw)) (norm_nonneg (ζ - w))
    have h2 := hd3 hζ hw (rho ζ ^ 3) (by positivity)
    have h3 := log_div_nonneg hζ (hKd hw)
    rw [ZB.kerM, norm_real, Real.norm_eq_abs]
    refine (abs_mKer_le hζ (hKd hw)).trans ?_
    calc _ ≤ 5 * (rho ζ ^ 3 * B ^ 4) * (4 * (1 + ‖ζ - w‖⁻¹)) := by gcongr
      _ = _ := by ring
  · have hr := rho_pos hζ
    have h1 : ‖(rho ζ ^ 2 / Real.pi * uKer ζ w ^ 2 * (ζ - w)⁻¹ : ℂ)‖ ≤
        rho ζ ^ 2 * B ^ 4 * ‖ζ - w‖⁻¹ := by
      rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, norm_inv, hpi, hrn hζ, div_eq_mul_inv]
      have h2 := (pow_le_pow_left₀ (norm_nonneg _) (hB ζ hζ w hw) 2).trans hB2
      calc _ ≤ rho ζ ^ 2 * 1 * B ^ 4 * ‖ζ - w‖⁻¹ := by gcongr
        _ = _ := by ring
    have h3 : ‖kerTbar ζ w‖ ≤ 3 * (rho ζ ^ 2 * B ^ 4) := by
      rw [kerTbar, RCLike.norm_conj]; exact ht hζ hw
    refine (norm_sub_le _ _).trans ((add_le_add h1 h3).trans ?_)
    have h4 : 0 ≤ rho ζ ^ 2 * B ^ 4 := by positivity
    have h5 : 0 ≤ rho ζ ^ 2 * B ^ 4 * ‖ζ - w‖⁻¹ := by positivity
    nlinarith
  · have hr := rho_pos hζ
    rw [ZB.kerH, norm_real, Real.norm_eq_abs]
    refine (abs_hKer_le hζ (hKd hw)).trans ?_
    nlinarith [hd3 hζ hw (rho ζ) hr.le, mul_nonneg hr.le hB40]
  · have hr := rho_pos hζ
    refine (norm_qKer_le hζ (hKd hw)).trans ?_
    nlinarith [hd3 hζ hw (rho ζ) hr.le, mul_nonneg hr.le hB40]
  · have h4 : 0 ≤ rho ζ ^ 2 * B ^ 4 := by positivity
    have := ht hζ hw
    nlinarith
  · have hr := rho_pos hζ
    have hu := hB ζ hζ w hw
    have hu2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
    have hu3 := pow_le_pow_left₀ (norm_nonneg _) hu 3
    have hu4 := pow_le_pow_left₀ (norm_nonneg _) hu 4
    have hw1 := (mem_disc.1 (hKd hw)).le
    have hz1 := (mem_disc.1 hζ).le
    have h1 : ‖uKer ζ w + uKer ζ w ^ 2 + uKer ζ w ^ 3‖ ≤ 3 * B ^ 4 := by
      refine norm_add₃_le.trans ?_
      rw [norm_pow, norm_pow]; linarith
    have h2 : ‖uKer ζ w ^ 2 + 2 * uKer ζ w ^ 3 + 3 * uKer ζ w ^ 4‖ ≤ 6 * B ^ 4 := by
      refine norm_add₃_le.trans ?_
      rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_ofNat,
        Complex.norm_ofNat]
      linarith
    have h3 : ‖(2 * rho ζ * ζ / Real.pi * w * (uKer ζ w + uKer ζ w ^ 2 + uKer ζ w ^ 3) : ℂ)‖ ≤
        2 * rho ζ * (3 * B ^ 4) := by
      rw [norm_mul, norm_mul, norm_div, norm_mul, norm_mul, hpi, hrn hζ, Complex.norm_ofNat,
        div_eq_mul_inv]
      calc _ ≤ 2 * rho ζ * 1 * 1 * 1 * (3 * B ^ 4) := by gcongr
        _ = _ := by ring
    have h4 : ‖(rho ζ ^ 2 / Real.pi * w ^ 2 *
        (uKer ζ w ^ 2 + 2 * uKer ζ w ^ 3 + 3 * uKer ζ w ^ 4) : ℂ)‖ ≤ rho ζ * (6 * B ^ 4) := by
      rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, hpi, hrn hζ, div_eq_mul_inv]
      have h5 : rho ζ ^ 2 ≤ rho ζ := by nlinarith [rho_le_one ζ]
      calc _ ≤ rho ζ * 1 * 1 ^ 2 * (6 * B ^ 4) := by gcongr
        _ = _ := by ring
    refine (norm_sub_le _ _).trans ((add_le_add h3 h4).trans ?_)
    nlinarith [mul_nonneg hr.le hB40]

/-- `∫_K |k(ζ, w)| dm(w)`, for the applications of Fubini's theorem. -/
theorem exists_lintegral_kernel_le {K : Set ℂ} (hK : IsCompact K) (hKd : K ⊆ disc) :
    ∃ C : ℝ≥0, ∀ ζ ∈ disc,
      ∫⁻ w in K, ‖kerM ζ w‖ₑ ≤ C * ENNReal.ofReal (rho ζ ^ 3) ∧
      ∫⁻ w in K, ‖kerH ζ w‖ₑ ≤ C * ENNReal.ofReal (rho ζ) ∧
      ∫⁻ w in K, ‖tKer ζ w‖ₑ ≤ C * ENNReal.ofReal (rho ζ ^ 2) := by
  obtain ⟨C, hC, hb⟩ := exists_kernelBounds hK hKd
  obtain ⟨D, hD, hi⟩ := exists_integral_inv_norm_le
  -- the common estimate
  have key (κ : ℂ → ℂ) (P : ℝ) (hP : 0 ≤ P) (z : ℂ) (hz : z ∈ disc)
      (h : ∀ w ∈ K, ‖κ w‖ ≤ C * P * (1 + ‖z - w‖⁻¹)) :
      ∫⁻ w in K, ‖κ w‖ₑ ≤ (C * (volume.real disc + D)).toNNReal * ENNReal.ofReal P := by
    have hc : IntegrableOn (fun _ : ℂ ↦ (1 : ℝ)) disc :=
      integrableOn_const measure_ball_lt_top.ne
    calc ∫⁻ w in K, ‖κ w‖ₑ ≤ ∫⁻ w in K, ENNReal.ofReal (C * P * (1 + ‖z - w‖⁻¹)) :=
          setLIntegral_mono' hK.measurableSet fun w hw ↦ by
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h w hw)
      _ ≤ ∫⁻ w in disc, ENNReal.ofReal (C * P * (1 + ‖z - w‖⁻¹)) := lintegral_mono_set hKd
      _ = ENNReal.ofReal (∫ w in disc, C * P * (1 + ‖z - w‖⁻¹)) :=
          (ofReal_integral_eq_lintegral_ofReal ((hc.add (hi z hz).1).const_mul _)
            (.of_forall fun w ↦ mul_nonneg (mul_nonneg hC hP)
              (add_nonneg zero_le_one (inv_nonneg.2 (norm_nonneg _))))).symm
      _ ≤ ENNReal.ofReal (C * (volume.real disc + D) * P) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_const_mul, integral_add hc (hi z hz).1]
          have h2 : ∫ _ in disc, (1 : ℝ) = volume.real disc := by simp
          rw [h2]
          calc _ ≤ C * P * (volume.real disc + D) := by gcongr; exact (hi z hz).2
            _ = _ := by ring
      _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]; rfl
  have weak {κ : ℂ → ℂ} {P : ℝ} {z : ℂ} (hP : 0 ≤ P) (h : ∀ w ∈ K, ‖κ w‖ ≤ C * P) :
      ∀ w ∈ K, ‖κ w‖ ≤ C * P * (1 + ‖z - w‖⁻¹) := fun w hw ↦ (h w hw).trans
    (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  refine ⟨(C * (volume.real disc + D)).toNNReal, fun ζ hζ ↦ ?_⟩
  have hr := (rho_pos hζ).le
  exact ⟨key _ _ (by positivity) ζ hζ (hb.kerM ζ hζ), key _ _ hr ζ hζ (weak hr (hb.kerH ζ hζ)),
    key _ _ (by positivity) ζ hζ (weak (by positivity) (hb.tKer ζ hζ))⟩

/-! ## (O2) -/

/-- The operator `T` maps functions `F` supported in `K × D` to functions of size
`C ρ(ζ₁)ⁿ sup |F(·, ζ₂)|` at each point `ζ` of the bidisc. -/
def DecayBound (K : Set ℂ) (C : ℝ) (n : ℕ) (T : (ℂ × ℂ → ℂ) → ℂ × ℂ → ℂ) : Prop :=
  ∀ ⦃F : ℂ × ℂ → ℂ⦄ ⦃ζ : ℂ × ℂ⦄ ⦃A : ℝ⦄, SuppFst K F → ζ ∈ (bidisc : Set (ℂ × ℂ)) →
    (∀ w ∈ disc, ‖F (w, ζ.2)‖ ≤ A) → ‖T F ζ‖ ≤ C * rho ζ.1 ^ n * A

/-- The decay estimates (O2) for the functions supported in `K × D`, with the constant `C`. -/
structure HasDecay (K : Set ℂ) (C : ℝ) : Prop where
  /-- The constant is nonnegative. -/
  nonneg : 0 ≤ C
  /-- `|M F| ≤ C ρ₀³ A`. -/
  opFst_kerM : DecayBound K C 3 (opFst kerM)
  /-- `|∂₀ M F| ≤ C ρ₀² A`. -/
  dz_opFst_kerM : DecayBound K C 2 fun F ↦ dz 0 (opFst kerM F)
  /-- `|∂̄₀ M F| ≤ C ρ₀² A`. -/
  dzbar_opFst_kerM : DecayBound K C 2 fun F ↦ dzbar 0 (opFst kerM F)
  /-- `|∂₀∂̄₀ M F - F| ≤ C ρ₀ A`. -/
  dz_dzbar_opFst_kerM : DecayBound K C 1 fun F ζ ↦ dz 0 (dzbar 0 (opFst kerM F)) ζ - F ζ
  /-- `|H F| ≤ C ρ₀ A`. -/
  opFst_kerH : DecayBound K C 1 (opFst kerH)
  /-- `|T F| ≤ C ρ₀² A`. -/
  opFst_tKer : DecayBound K C 2 (opFst tKer)
  /-- `|T̄ F| ≤ C ρ₀² A`. -/
  opFst_kerTbar : DecayBound K C 2 (opFst kerTbar)
  /-- `|∂₀ T F| ≤ C ρ₀ A`. -/
  dz_opFst_tKer : DecayBound K C 1 fun F ↦ dz 0 (opFst tKer F)
  /-- `|∂̄₀ T F| ≤ C ρ₀ A`. -/
  dzbar_opFst_tKer : DecayBound K C 1 fun F ↦ dzbar 0 (opFst tKer F)

/-- (O2) -/
theorem exists_hasDecay {K : Set ℂ} (hK : IsCompact K) (hKd : K ⊆ disc) :
    ∃ C, HasDecay K C := by
  obtain ⟨C, hC, hb⟩ := exists_kernelBounds hK hKd
  obtain ⟨D, hD, hi⟩ := exists_norm_integral_le
  have sing {k : ℂ → ℂ → ℂ} {n : ℕ}
      (hk : ∀ ζ ∈ disc, ∀ w ∈ K, ‖k ζ w‖ ≤ C * rho ζ ^ n * (1 + ‖ζ - w‖⁻¹)) :
      DecayBound K (D * C) n (opFst k) := fun F ζ A hF hζ hA ↦ by
    have hr := (rho_pos hζ.1).le
    have h := hi K ζ.1 (k ζ.1) (fun w ↦ F (w, ζ.2)) (C * rho ζ.1 ^ n) A hζ.1 (by positivity)
      (fun w hw _ ↦ hk ζ.1 hζ.1 w hw) hA (fun w hw ↦ hF.eq_zero w hw ζ.2 hζ.2)
    calc _ ≤ D * (C * rho ζ.1 ^ n) * A := h
      _ = _ := by ring
  have reg {k : ℂ → ℂ → ℂ} {n : ℕ} (hk : ∀ ζ ∈ disc, ∀ w ∈ K, ‖k ζ w‖ ≤ C * rho ζ ^ n) :
      DecayBound K (D * C) n (opFst k) := sing fun ζ hζ w hw ↦ (hk ζ hζ w hw).trans
    (le_mul_of_one_le_right (mul_nonneg hC (pow_nonneg (rho_pos hζ).le n))
      (le_add_of_nonneg_right (by positivity)))
  have cpt {F : ℂ × ℂ → ℂ} (hF : SuppFst K F) : FstCompact F := ⟨K, hKd, hK, hF⟩
  have hH : DecayBound K (D * C) 1 (opFst kerH) := reg (by simpa using hb.kerH)
  refine ⟨D * C, by positivity, sing hb.kerM, fun F ζ A hF hζ hA ↦ ?_, fun F ζ A hF hζ hA ↦ ?_,
    fun F ζ A hF hζ hA ↦ ?_, hH, reg hb.tKer, reg fun ζ hζ w hw ↦ ?_, fun F ζ A hF hζ hA ↦ ?_,
    fun F ζ A hF hζ hA ↦ ?_⟩
  · simp only [dz_zero_opFst_kerM_eq (cpt hF) hζ]
    exact sing hb.dzM hF hζ hA
  · simp only [dzbar_zero_opFst_kerM_eq (cpt hF) hζ]
    refine sing (k := fun ζ w ↦ conj (dzM ζ w)) (fun ζ hζ w hw ↦ ?_) hF hζ hA
    rw [RCLike.norm_conj]; exact hb.dzM ζ hζ w hw
  · have h : dz 0 (dzbar 0 (opFst kerM F)) ζ - F ζ = -opFst kerH F ζ := by
      rw [dz_dzbar_opFst_kerM (cpt hF) hζ]; ring
    simp only [h, norm_neg]
    exact hH hF hζ hA
  · rw [kerTbar, RCLike.norm_conj]; exact hb.tKer ζ hζ w hw
  · simp only [dz_zero_opFst_tKer (cpt hF) hζ]
    exact reg (k := qKer) (by simpa using hb.qKer) hF hζ hA
  · simp only [dzbar_zero_opFst_tKer (cpt hF) hζ]
    exact reg (k := dzbarT) (by simpa using hb.dzbarT) hF hζ hA

/-- The same estimate for the operator in the second variable. -/
theorem DecayBound.snd {K : Set ℂ} {C A : ℝ} {n : ℕ} {T : (ℂ × ℂ → ℂ) → ℂ × ℂ → ℂ}
    (h : DecayBound K C n T) {F : ℂ × ℂ → ℂ} {ζ : ℂ × ℂ} (hF : SuppSnd K F)
    (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) (hA : ∀ w ∈ disc, ‖F (ζ.1, w)‖ ≤ A) :
    ‖T (F ∘ Prod.swap) ζ.swap‖ ≤ C * rho ζ.2 ^ n * A :=
  h (F := F ∘ Prod.swap) (ζ := ζ.swap) hF (swap_mem_bidisc.2 hζ) hA

namespace HasDecay

variable {K : Set ℂ} {C A : ℝ} {F : ℂ × ℂ → ℂ} {ζ : ℂ × ℂ}

/-- `|M₁ F| ≤ C ρ₁³ A`. -/
theorem opSnd_kerM (h : HasDecay K C) (hF : SuppSnd K F) (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ)))
    (hA : ∀ w ∈ disc, ‖F (ζ.1, w)‖ ≤ A) : ‖opSnd kerM F ζ‖ ≤ C * rho ζ.2 ^ 3 * A := by
  rw [opSnd_eq]
  exact h.opFst_kerM.snd hF hζ hA

/-- `|∂₁ M₁ F| ≤ C ρ₁² A`. -/
theorem dz_opSnd_kerM (h : HasDecay K C) (hF : SuppSnd K F) (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ)))
    (hA : ∀ w ∈ disc, ‖F (ζ.1, w)‖ ≤ A) : ‖dz 1 (opSnd kerM F) ζ‖ ≤ C * rho ζ.2 ^ 2 * A := by
  rw [(dz_opSnd _ _ _).1]
  exact h.dz_opFst_kerM.snd hF hζ hA

/-- `|∂̄₁ M₁ F| ≤ C ρ₁² A`. -/
theorem dzbar_opSnd_kerM (h : HasDecay K C) (hF : SuppSnd K F) (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ)))
    (hA : ∀ w ∈ disc, ‖F (ζ.1, w)‖ ≤ A) :
    ‖dzbar 1 (opSnd kerM F) ζ‖ ≤ C * rho ζ.2 ^ 2 * A := by
  rw [(dz_opSnd _ _ _).2.1]
  exact h.dzbar_opFst_kerM.snd hF hζ hA

/-- `|H₁ F| ≤ C ρ₁ A`. -/
theorem opSnd_kerH (h : HasDecay K C) (hF : SuppSnd K F) (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ)))
    (hA : ∀ w ∈ disc, ‖F (ζ.1, w)‖ ≤ A) : ‖opSnd kerH F ζ‖ ≤ C * rho ζ.2 ^ 1 * A := by
  rw [opSnd_eq]
  exact h.opFst_kerH.snd hF hζ hA

/-- `|T₁ F| ≤ C ρ₁² A`. -/
theorem opSnd_tKer (h : HasDecay K C) (hF : SuppSnd K F) (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ)))
    (hA : ∀ w ∈ disc, ‖F (ζ.1, w)‖ ≤ A) : ‖opSnd tKer F ζ‖ ≤ C * rho ζ.2 ^ 2 * A := by
  rw [opSnd_eq]
  exact h.opFst_tKer.snd hF hζ hA

/-- `|T̄₁ F| ≤ C ρ₁² A`. -/
theorem opSnd_kerTbar (h : HasDecay K C) (hF : SuppSnd K F) (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ)))
    (hA : ∀ w ∈ disc, ‖F (ζ.1, w)‖ ≤ A) : ‖opSnd kerTbar F ζ‖ ≤ C * rho ζ.2 ^ 2 * A := by
  rw [opSnd_eq]
  exact h.opFst_kerTbar.snd hF hζ hA

end HasDecay

/-! ## The function `G = T₀ ∂₀ M₁ ∂̄₁φ` -/

/-- An operator in the second variable preserves the support in the first one. -/
theorem SuppFst.opSnd {K : Set ℂ} {F : ℂ × ℂ → ℂ} (hF : SuppFst K F) {k : ℂ → ℂ → ℂ}
    (h : ContDiffOn ℝ ∞ (opSnd k F) bidisc) : SuppFst K (opSnd k F) := by
  refine ⟨h, fun w hw ζ₂ _ ↦ ?_⟩
  have h1 : EqOn (fun w' ↦ k ζ₂ w' * F (w, w')) (fun _ ↦ 0) disc := fun w' hw' ↦ by
    simp only [hF.eq_zero w hw w' hw', mul_zero]
  simp only [ZB.opSnd]
  rw [setIntegral_congr_fun isOpen_disc.measurableSet h1]
  simp

/-- A test function and its derivatives are bounded. -/
theorem exists_bound_testFunction (φ : 𝓓(bidisc, ℂ)) : ∃ A : ℝ, ∀ z, ‖φ z‖ ≤ A :=
  φ.contDiff.continuous.bounded_above_of_compact_support φ.hasCompactSupport

/-- `M φ` and its derivatives in the first variable, for a test function `φ`: the form used when
`ζ₂` stays in a compact set. -/
theorem exists_opFst_kerM_bounds (φ : 𝓓(bidisc, ℂ)) : ∃ C : ℝ≥0, ∀ ζ ∈ bidisc,
    ‖opFst kerM φ ζ‖ ≤ C * rho ζ.1 ^ 3 ∧ ‖dz 0 (opFst kerM φ) ζ‖ ≤ C * rho ζ.1 ^ 2 ∧
      ‖dzbar 0 (opFst kerM φ) ζ‖ ≤ C * rho ζ.1 ^ 2 ∧
      ‖dz 0 (dzbar 0 (opFst kerM φ)) ζ‖ ≤ C := by
  obtain ⟨K, hKd, hK, hf, _⟩ := exists_suppFst_suppSnd φ
  obtain ⟨C, hC⟩ := exists_hasDecay hK hKd
  obtain ⟨A, hA⟩ := exists_bound_testFunction φ
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hC0 := hC.nonneg
  refine ⟨⟨(C + 1) * A, by positivity⟩, fun ζ hζ ↦ ?_⟩
  have hr := (rho_pos (mem_bidisc.1 hζ).1).le
  have mono {x : ℝ} (n : ℕ) (h : x ≤ C * rho ζ.1 ^ n * A) : x ≤ (C + 1) * A * rho ζ.1 ^ n := by
    have : 0 ≤ A * rho ζ.1 ^ n := by positivity
    linarith
  refine ⟨mono 3 (hC.opFst_kerM hf hζ fun w _ ↦ hA _),
    mono 2 (hC.dz_opFst_kerM hf hζ fun w _ ↦ hA _),
    mono 2 (hC.dzbar_opFst_kerM hf hζ fun w _ ↦ hA _), ?_⟩
  have h := hC.dz_dzbar_opFst_kerM hf hζ fun w _ ↦ hA _
  have h1 : C * rho ζ.1 ^ 1 * A ≤ C * 1 * A := by
    rw [pow_one]; gcongr; exact rho_le_one _
  have h2 := norm_le_norm_add_norm_sub' (dz 0 (dzbar 0 (opFst kerM φ)) ζ) (φ ζ)
  change _ ≤ (C + 1) * A
  linarith [hA ζ]

/-- The function `G = T₀ ∂₀ M₁ ∂̄₁φ`. -/
def mixedG (φ : ℂ × ℂ → ℂ) : ℂ × ℂ → ℂ := opFst tKer (dz 0 (opSnd kerM (dzbar 1 φ)))

/-- The function `∂₀ M₁ ∂̄₁φ = M₁ ∂₀∂̄₁φ` is smooth, with compact support in the first variable. -/
theorem fstCompact_opSnd_kerM_dzbar (φ : 𝓓(bidisc, ℂ)) :
    FstCompact (opSnd kerM (dzbar 1 φ)) := by
  obtain ⟨K, hKd, hK, h1, _⟩ := exists_suppFst_suppSnd φ
  exact ⟨K, hKd, hK, (h1.dzbar hK.isClosed 1).opSnd
    (contDiffOn_opSnd contDiffOn_opFst_kerM ((SndCompact.of_testFunction φ).dzbar 1))⟩

theorem contDiffOn_mixedG (φ : 𝓓(bidisc, ℂ)) : ContDiffOn ℝ ∞ (mixedG φ) bidisc :=
  contDiffOn_opFst_tKer ((fstCompact_opSnd_kerM_dzbar φ).dz 0)

/-- `∂₀G = H₀ M₁ ∂₀∂̄₁φ`. -/
theorem dz_zero_mixedG (φ : 𝓓(bidisc, ℂ)) {ζ : ℂ × ℂ} (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) :
    dz 0 (mixedG φ) ζ = opFst kerH (opSnd kerM (dz 0 (dzbar 1 φ))) ζ := by
  rw [mixedG, ← opFst_kerH_dz_eq (fstCompact_opSnd_kerM_dzbar φ) hζ]
  exact opFst_congr (fun ζ hζ ↦
    (dz_zero_opSnd_kerM ((SndCompact.of_testFunction φ).dzbar 1) hζ).1) hζ

/-- `∂₁G = T₀ ∂₀φ - T₀ T̄₁ ∂₀∂̄₁φ`. -/
theorem dz_one_mixedG (φ : 𝓓(bidisc, ℂ)) {ζ : ℂ × ℂ} (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) :
    dz 1 (mixedG φ) ζ = opFst tKer (dz 0 φ) ζ -
      opFst tKer (opSnd kerTbar (dz 0 (dzbar 1 φ))) ζ := by
  have hs := SndCompact.of_testFunction φ
  have hf := FstCompact.of_testFunction φ
  have hX := contDiffOn_opSnd contDiffOn_opFst_kerM (hs.dzbar 1)
  have hTs : ContDiffOn ℝ ∞ (opSnd kerTbar (dzbar 1 φ)) bidisc :=
    contDiffOn_opSnd contDiffOn_opFst_kerTbar (hs.dzbar 1)
  have hTs' : ContDiffOn ℝ ∞ (opSnd kerTbar (dz 0 (dzbar 1 φ))) bidisc :=
    contDiffOn_opSnd contDiffOn_opFst_kerTbar ((hs.dzbar 1).dz 0)
  have hTf : FstCompact (opSnd kerTbar (dz 0 (dzbar 1 φ))) := by
    obtain ⟨K, hKd, hK, h⟩ := (hf.dzbar 1).dz 0
    exact ⟨K, hKd, hK, h.opSnd hTs'⟩
  -- `∂₁∂₀ M₁ ∂̄₁φ = ∂₀φ - T̄₁ ∂₀∂̄₁φ`
  have h1 : EqOn (dz 1 (dz 0 (opSnd kerM (dzbar 1 φ))))
      (fun ζ ↦ dz 0 φ ζ - opSnd kerTbar (dz 0 (dzbar 1 φ)) ζ) bidisc := fun ζ hζ ↦ by
    have h2 := differentiableAt_of_contDiffOn hf.contDiffOn hζ
    have h3 := differentiableAt_of_contDiffOn hTs hζ
    have h4 : dz 0 (fun ζ ↦ φ ζ - opSnd kerTbar (dzbar 1 φ) ζ) ζ =
        dz 0 φ ζ - dz 0 (opSnd kerTbar (dzbar 1 φ)) ζ := by
      have h5 : fderiv ℝ (fun ζ ↦ φ ζ - opSnd kerTbar (dzbar 1 φ) ζ) ζ =
        fderiv ℝ φ ζ - fderiv ℝ (opSnd kerTbar (dzbar 1 φ)) ζ := fderiv_sub h2 h3
      simp only [dz, h5, _root_.sub_apply]; ring
    rw [dz_dz_comm hX 1 0 hζ, dz_congr (fun ζ hζ ↦ dz_opSnd_kerM_dzbar hs hζ) 0 hζ, h4,
      (dz_zero_opSnd_kerTbar (hs.dzbar 1) hζ).1]
  rw [mixedG, (dz_one_opFst_tKer ((fstCompact_opSnd_kerM_dzbar φ).dz 0) hζ).1, opFst_congr h1 hζ]
  simp only [opFst, mul_sub]
  exact integral_sub (integrable_opFst_of_smooth contDiffOn_tKer (hf.dz 0) hζ)
    (integrable_opFst_of_smooth contDiffOn_tKer hTf hζ)

/-- The bounds of `G` and its derivatives. -/
theorem exists_mixedG_bounds (φ : 𝓓(bidisc, ℂ)) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ζ ∈ (bidisc : Set (ℂ × ℂ)),
      ‖mixedG φ ζ‖ ≤ C * rho ζ.1 ^ 2 * rho ζ.2 ^ 3 ∧
      ‖dz 1 (mixedG φ) ζ‖ ≤ C * rho ζ.1 ^ 2 * rho ζ.2 ^ 2 ∧
      ‖dz 0 (mixedG φ) ζ‖ ≤ C * rho ζ.1 * rho ζ.2 ^ 3 := by
  obtain ⟨K, hKd, hK, hf, hs⟩ := exists_suppFst_suppSnd φ
  have hcl := hK.isClosed
  obtain ⟨C, hC⟩ := exists_hasDecay hK hKd
  have hsc : SndCompact φ := ⟨K, hKd, hK, hs⟩
  -- `ψ = ∂₀∂̄₁φ`
  have hψs : SuppSnd K (dz 0 (dzbar 1 φ)) := by
    have h : dz 0 (dzbar 1 φ) ∘ Prod.swap = dz 1 (dzbar 0 (φ ∘ Prod.swap)) := by
      rw [(comp_swap_dz_one _).2.2.1, (comp_swap_dz_one _).2.1]
    rw [SuppSnd, h]
    exact (hs.dzbar hcl 0).dz hcl 1
  have hψf : SuppFst K (dz 0 (dzbar 1 φ)) := (hf.dzbar hcl 1).dz hcl 0
  obtain ⟨A, hA⟩ := exists_bound_testFunction (testDz 0 (testDzbar 1 φ))
  replace hA (z : ℂ × ℂ) : ‖dz 0 (dzbar 1 φ) z‖ ≤ A := hA z
  have hψc : SndCompact (dz 0 (dzbar 1 φ)) := ⟨K, hKd, hK, hψs⟩
  have hX : SuppFst K (opSnd kerM (dz 0 (dzbar 1 φ))) :=
    hψf.opSnd (contDiffOn_opSnd contDiffOn_opFst_kerM hψc)
  have hXb {ζ : ℂ × ℂ} (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) (w : ℂ) (hw : w ∈ disc) :
      ‖opSnd kerM (dz 0 (dzbar 1 φ)) (w, ζ.2)‖ ≤ C * rho ζ.2 ^ 3 * A :=
    hC.opSnd_kerM (ζ := (w, ζ.2)) hψs ⟨hw, hζ.2⟩ fun w' _ ↦ hA _
  have hYb {ζ : ℂ × ℂ} (hζ : ζ ∈ (bidisc : Set (ℂ × ℂ))) (w : ℂ) (hw : w ∈ disc) :
      ‖dz 1 (opSnd kerM (dz 0 (dzbar 1 φ))) (w, ζ.2)‖ ≤ C * rho ζ.2 ^ 2 * A :=
    hC.dz_opSnd_kerM (ζ := (w, ζ.2)) hψs ⟨hw, hζ.2⟩ fun w' _ ↦ hA _
  have hcomm : EqOn (dz 0 (opSnd kerM (dzbar 1 φ))) (opSnd kerM (dz 0 (dzbar 1 φ))) bidisc :=
    fun ζ hζ ↦ (dz_zero_opSnd_kerM (hsc.dzbar 1) hζ).1
  have hG : EqOn (mixedG φ) (opFst tKer (opSnd kerM (dz 0 (dzbar 1 φ)))) bidisc :=
    opFst_congr hcomm
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hC0 := hC.nonneg
  refine ⟨C * C * A, by positivity, fun ζ hζ ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [hG hζ]
    calc _ ≤ C * rho ζ.1 ^ 2 * (C * rho ζ.2 ^ 3 * A) := hC.opFst_tKer hX hζ (hXb hζ)
      _ = _ := by ring
  · rw [dz_congr hG 1 hζ, (dz_one_opFst_tKer ⟨K, hKd, hK, hX⟩ hζ).1]
    calc _ ≤ C * rho ζ.1 ^ 2 * (C * rho ζ.2 ^ 2 * A) :=
          hC.opFst_tKer (hX.dz hcl 1) hζ (hYb hζ)
      _ = _ := by ring
  · rw [dz_zero_mixedG φ hζ]
    calc _ ≤ C * rho ζ.1 ^ 1 * (C * rho ζ.2 ^ 3 * A) := hC.opFst_kerH hX hζ (hXb hζ)
      _ = _ := by ring

/-- The bounds of the products `H₀ M₁ φ` and `T₀ T̄₁ φ`. -/
theorem exists_product_bounds (φ : 𝓓(bidisc, ℂ)) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ζ ∈ (bidisc : Set (ℂ × ℂ)),
      ‖opFst kerH (opSnd kerM φ) ζ‖ ≤ C * rho ζ.1 * rho ζ.2 ^ 3 ∧
      ‖opFst tKer (opSnd kerTbar φ) ζ‖ ≤ C * rho ζ.1 ^ 2 * rho ζ.2 ^ 2 ∧
      ‖opFst kerTbar (opSnd tKer φ) ζ‖ ≤ C * rho ζ.1 ^ 2 * rho ζ.2 ^ 2 := by
  obtain ⟨K, hKd, hK, hf, hs⟩ := exists_suppFst_suppSnd φ
  obtain ⟨C, hC⟩ := exists_hasDecay hK hKd
  obtain ⟨A, hA⟩ := exists_bound_testFunction φ
  have hsc : SndCompact φ := ⟨K, hKd, hK, hs⟩
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hC0 := hC.nonneg
  refine ⟨C * C * A, by positivity, fun ζ hζ ↦ ⟨?_, ?_, ?_⟩⟩
  · calc _ ≤ C * rho ζ.1 ^ 1 * (C * rho ζ.2 ^ 3 * A) := hC.opFst_kerH
          (hf.opSnd (contDiffOn_opSnd contDiffOn_opFst_kerM hsc)) hζ fun w hw ↦
            hC.opSnd_kerM (ζ := (w, ζ.2)) hs ⟨hw, hζ.2⟩ fun w' _ ↦ hA _
      _ = _ := by ring
  · calc _ ≤ C * rho ζ.1 ^ 2 * (C * rho ζ.2 ^ 2 * A) := hC.opFst_tKer
          (hf.opSnd (contDiffOn_opSnd contDiffOn_opFst_kerTbar hsc)) hζ fun w hw ↦
            hC.opSnd_kerTbar (ζ := (w, ζ.2)) hs ⟨hw, hζ.2⟩ fun w' _ ↦ hA _
      _ = _ := by ring
  · calc _ ≤ C * rho ζ.1 ^ 2 * (C * rho ζ.2 ^ 2 * A) := hC.opFst_kerTbar
          (hf.opSnd (contDiffOn_opSnd contDiffOn_opFst_tKer hsc)) hζ fun w hw ↦
            hC.opSnd_tKer (ζ := (w, ζ.2)) hs ⟨hw, hζ.2⟩ fun w' _ ↦ hA _
      _ = _ := by ring

end ZB
