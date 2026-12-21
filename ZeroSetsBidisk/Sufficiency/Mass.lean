/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.Stub.D

/-!
# The mass of the slices

Measurability of the kernels, `s`-finiteness of the slice kernels, and the equivalence between
`∫ f dm < ∞`, where `f = sliceMass κ₁ κ₂ ε`, and the weighted Blaschke condition of Theorem 2.4.
-/

public section

open MeasureTheory Metric Set ProbabilityTheory
open scoped ENNReal NNReal ComplexConjugate

namespace ZB

/-! ## Measurability -/

theorem measurableSet_disc : MeasurableSet disc := isOpen_ball.measurableSet

theorem measurableSet_bidisc : MeasurableSet (bidisc : Set (ℂ × ℂ)) := bidisc.isOpen.measurableSet

theorem mem_bidisc {z : ℂ × ℂ} : z ∈ bidisc ↔ z.1 ∈ disc ∧ z.2 ∈ disc := Iff.rfl

theorem rho_pos {z : ℂ} (hz : z ∈ disc) : 0 < rho z := by
  have : ‖z‖ < 1 := by simpa [disc] using hz
  have := norm_nonneg z
  unfold rho; nlinarith

theorem rho_le_one (z : ℂ) : rho z ≤ 1 := by unfold rho; nlinarith [sq_nonneg ‖z‖]

theorem measurable_rho : Measurable rho := by unfold rho; fun_prop

theorem measurable_mKer : Measurable (Function.uncurry mKer) := by
  unfold mKer Function.uncurry rho; fun_prop

theorem measurable_hKer : Measurable (Function.uncurry hKer) := by
  unfold hKer Function.uncurry rho; fun_prop

theorem measurable_tKer : Measurable (Function.uncurry tKer) := by
  unfold tKer Function.uncurry rho; fun_prop

theorem measurable_bKer : Measurable (Function.uncurry bKer) := by
  unfold bKer Function.uncurry rho; fun_prop

section comp

variable {X : Type*} [MeasurableSpace X] {f g : X → ℂ}

theorem measurable_mKer_comp (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ mKer (f x) (g x) :=
  (measurable_mKer.comp (hf.prodMk hg) :)

theorem measurable_hKer_comp (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ hKer (f x) (g x) :=
  (measurable_hKer.comp (hf.prodMk hg) :)

theorem measurable_tKer_comp (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ tKer (f x) (g x) :=
  (measurable_tKer.comp (hf.prodMk hg) :)

theorem measurable_bKer_comp (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ bKer (f x) (g x) :=
  (measurable_bKer.comp (hf.prodMk hg) :)

end comp

theorem volume_disc_lt_top : volume disc < ∞ := measure_ball_lt_top

theorem volume_restrict_bidisc : (volume : Measure (ℂ × ℂ)).restrict bidisc =
    (volume.restrict disc).prod (volume.restrict disc) := by
  rw [Measure.prod_restrict]; rfl

theorem measurableSet_pdisc_graph (ε : ℝ) : MeasurableSet {q : ℂ × ℂ | q.1 ∈ pdisc ε q.2} := by
  have h1 : MeasurableSet {q : ℂ × ℂ | q.1 ∈ disc} := measurable_fst measurableSet_disc
  have h2 : MeasurableSet {q : ℂ × ℂ | ‖q.1 - q.2‖ / ‖1 - conj q.1 * q.2‖ < ε} :=
    measurableSet_lt (by fun_prop) measurable_const
  exact h1.inter h2

/-! ## Slice kernels are `s`-finite -/

/-- A kernel of finite measures is `s`-finite (no uniform bound is needed). -/
theorem isSFiniteKernel_of_lt_top {κ : Kernel ℂ ℂ} (h : ∀ w, κ w univ < ∞) :
    IsSFiniteKernel κ := by
  classical
  have hs : ∀ m : ℕ, MeasurableSet {w | ⌊(κ w univ).toReal⌋₊ = m} := fun m ↦
    ((Nat.measurable_floor.comp (Kernel.measurable_coe κ MeasurableSet.univ).ennreal_toReal)
      (measurableSet_singleton m))
  have hsum : κ = Kernel.sum fun m : ℕ ↦ Kernel.piecewise (hs m) κ 0 := by
    ext w A hA
    rw [Kernel.sum_apply, Measure.sum_apply _ hA, tsum_eq_single ⌊(κ w univ).toReal⌋₊]
    · simp [Kernel.piecewise_apply]
    · intro m hm
      simp [Kernel.piecewise_apply, hm.symm]
  rw [hsum]
  refine Kernel.isSFiniteKernel_sum (hκs := fun m ↦ ?_)
  have : IsFiniteKernel (Kernel.piecewise (hs m) κ 0) := by
    refine ⟨⟨m + 1, by finiteness, fun w ↦ ?_⟩⟩
    by_cases hw : ⌊(κ w univ).toReal⌋₊ = m
    · have h1 : (κ w univ).toReal ≤ m + 1 := by
        rw [← hw]; exact (Nat.lt_floor_add_one _).le
      have h2 := (ENNReal.toReal_le_toReal (h w).ne (b := m + 1) (by finiteness)).1
        (by rw [ENNReal.toReal_add (by simp) (by simp)]; simpa using h1)
      simpa [Kernel.piecewise_apply, hw] using h2
    · simp [Kernel.piecewise_apply, hw]
  infer_instance

/-- Slice kernels are `s`-finite. -/
theorem IsSliceKernel.isSFiniteKernel {κ : Kernel ℂ ℂ} (hκ : IsSliceKernel κ) :
    IsSFiniteKernel κ := by
  let K : ℕ → Set ℂ := fun n ↦ closedBall 0 (1 - 1 / ((n : ℝ) + 1))
  have hK : ∀ n, MeasurableSet (K n) := fun n ↦ isClosed_closedBall.measurableSet
  have hKd : ∀ n, K n ⊆ disc := fun n ↦ closedBall_subset_ball (by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith)
  have hU : ⋃ n, disjointed K n = disc := by
    rw [iUnion_disjointed]
    refine Subset.antisymm (iUnion_subset hKd) fun z hz ↦ ?_
    have hz' : 0 < 1 - ‖z‖ := by
      have : ‖z‖ < 1 := by simpa [disc] using hz
      linarith
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hz'
    exact mem_iUnion.2 ⟨n, by simp only [K, mem_closedBall, dist_zero_right]; linarith⟩
  have hD : ∀ n, MeasurableSet (disjointed K n) := fun n ↦ MeasurableSet.disjointed hK n
  have hsum : κ = Kernel.sum fun n ↦ κ.restrict (hD n) := by
    ext w A -
    rw [Kernel.sum_apply]
    simp only [Kernel.restrict_apply]
    rw [← Measure.restrict_iUnion (disjoint_disjointed K) hD, hU,
      Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ z ∂κ w, z ∈ disc from hκ.measure_compl w)]
  rw [hsum]
  refine Kernel.isSFiniteKernel_sum (hκs := fun n ↦ isSFiniteKernel_of_lt_top fun w ↦ ?_)
  rw [Kernel.restrict_apply, Measure.restrict_apply_univ]
  exact (measure_mono (disjointed_subset K n)).trans_lt
    (hκ.lt_top w (K n) (hKd n) (isCompact_closedBall 0 _))

/-! ## Areas and masses -/

/-- Fubini: `∫_D μ(D_z) dm(z) = ∫ |D_ζ| dμ(ζ)`. -/
theorem lintegral_measure_pdisc {μ : Measure ℂ} [SFinite μ] (hμ : μ discᶜ = 0) (ε : ℝ) :
    ∫⁻ z in disc, μ (pdisc ε z) = ∫⁻ ζ, volume (pdisc ε ζ) ∂μ := by
  have hG := measurableSet_pdisc_graph ε
  have hd : ∀ᵐ ζ ∂μ, ζ ∈ disc := hμ
  calc ∫⁻ z in disc, μ (pdisc ε z)
      = ∫⁻ z in disc, ∫⁻ ζ, {q : ℂ × ℂ | q.1 ∈ pdisc ε q.2}.indicator 1 (ζ, z) ∂μ := by
        refine lintegral_congr fun z ↦ ?_
        have hm : MeasurableSet (pdisc ε z) := measurable_prodMk_right (y := z) hG
        rw [← lintegral_indicator_one hm]
        rfl
    _ = ∫⁻ ζ, (∫⁻ z in disc, {q : ℂ × ℂ | q.1 ∈ pdisc ε q.2}.indicator 1 (ζ, z)) ∂μ := by
        refine lintegral_lintegral_swap (f := fun z ζ ↦
          {q : ℂ × ℂ | q.1 ∈ pdisc ε q.2}.indicator (1 : ℂ × ℂ → ℝ≥0∞) (ζ, z)) ?_
        exact ((measurable_one.indicator hG).comp measurable_swap).aemeasurable
    _ = ∫⁻ ζ, volume (pdisc ε ζ) ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hd] with ζ hζ
        have hm : MeasurableSet {z : ℂ | ζ ∈ pdisc ε z} := measurable_prodMk_left hG
        have h1 : (fun z ↦ {q : ℂ × ℂ | q.1 ∈ pdisc ε q.2}.indicator (1 : ℂ × ℂ → ℝ≥0∞) (ζ, z)) =
            {z : ℂ | ζ ∈ pdisc ε z}.indicator 1 := rfl
        rw [h1, lintegral_indicator_one hm, Measure.restrict_apply hm]
        congr 1
        ext z
        exact ⟨fun h ↦ (mem_pdisc_comm hζ h.2).1 h.1, fun h ↦ ⟨(mem_pdisc_comm hζ h.1).2 h, h.1⟩⟩

/-- The mass `∫_{D²} κ_w(D_z)` is comparable with `∫_D ∫ (1 - |ζ|²)² dκ_w dm(w)`. -/
theorem exists_lintegral_kernel_pdisc_le {ε : ℝ} (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ κ : Kernel ℂ ℂ, IsSliceKernel κ →
      ∫⁻ w in disc, ∫⁻ z in disc, κ w (pdisc ε z) ≤
        C * ∫⁻ w in disc, ∫⁻ ζ, ENNReal.ofReal (rho ζ ^ 2) ∂κ w := by
  obtain ⟨C, hC⟩ := volume_pdisc_le hε1
  refine ⟨C, fun κ hκ ↦ ?_⟩
  have := hκ.isSFiniteKernel
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono fun w ↦ ?_
  rw [lintegral_measure_pdisc (hκ.measure_compl w), ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [show ∀ᵐ ζ ∂κ w, ζ ∈ disc from hκ.measure_compl w] with ζ hζ using hC ζ hζ

theorem exists_lintegral_rho_sq_le {ε : ℝ} (hε0 : 0 < ε) :
    ∃ C : ℝ≥0, ∀ κ : Kernel ℂ ℂ, IsSliceKernel κ →
      ∫⁻ w in disc, ∫⁻ ζ, ENNReal.ofReal (rho ζ ^ 2) ∂κ w ≤
        C * ∫⁻ w in disc, ∫⁻ z in disc, κ w (pdisc ε z) := by
  obtain ⟨C, hC⟩ := volume_pdisc_ge hε0
  refine ⟨C, fun κ hκ ↦ ?_⟩
  have := hκ.isSFiniteKernel
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono fun w ↦ ?_
  rw [lintegral_measure_pdisc (hκ.measure_compl w), ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [show ∀ᵐ ζ ∂κ w, ζ ∈ disc from hκ.measure_compl w] with ζ hζ using hC ζ hζ

/-- `(w, z) ↦ κ_w(D_z)` is measurable. -/
theorem measurable_kernel_pdisc (κ : Kernel ℂ ℂ) [IsSFiniteKernel κ] (ε : ℝ) :
    Measurable fun q : ℂ × ℂ ↦ κ q.1 (pdisc ε q.2) := by
  have h : MeasurableSet {q : (ℂ × ℂ) × ℂ | q.2 ∈ pdisc ε q.1.2} :=
    (measurable_snd.prodMk (measurable_snd.comp measurable_fst)) (measurableSet_pdisc_graph ε)
  exact Kernel.measurable_kernel_prodMk_left (κ := κ.comap Prod.fst measurable_fst) h

theorem measurable_sliceMass {κ₁ κ₂ : Kernel ℂ ℂ} (h₁ : IsSliceKernel κ₁) (h₂ : IsSliceKernel κ₂)
    (ε : ℝ) : Measurable (sliceMass κ₁ κ₂ ε) := by
  have := h₁.isSFiniteKernel
  have := h₂.isSFiniteKernel
  exact ((measurable_kernel_pdisc κ₁ ε).comp measurable_swap).add (measurable_kernel_pdisc κ₂ ε)

/-- Tonelli on the bidisc, first variable outside. -/
theorem lintegral_bidisc {F : ℂ × ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z in (bidisc : Set (ℂ × ℂ)), F z = ∫⁻ z₁ in disc, ∫⁻ z₂ in disc, F (z₁, z₂) := by
  rw [volume_restrict_bidisc, lintegral_prod _ hF.aemeasurable]

/-- Tonelli on the bidisc, second variable outside. -/
theorem lintegral_bidisc_symm {F : ℂ × ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z in (bidisc : Set (ℂ × ℂ)), F z = ∫⁻ z₂ in disc, ∫⁻ z₁ in disc, F (z₁, z₂) := by
  rw [volume_restrict_bidisc, lintegral_prod_symm _ hF.aemeasurable]

theorem lintegral_sliceMass {κ₁ κ₂ : Kernel ℂ ℂ} (h₁ : IsSliceKernel κ₁) (h₂ : IsSliceKernel κ₂)
    (ε : ℝ) : ∫⁻ z in (bidisc : Set (ℂ × ℂ)), sliceMass κ₁ κ₂ ε z =
      (∫⁻ w in disc, ∫⁻ z in disc, κ₁ w (pdisc ε z)) +
        ∫⁻ w in disc, ∫⁻ z in disc, κ₂ w (pdisc ε z) := by
  have := h₁.isSFiniteKernel
  have := h₂.isSFiniteKernel
  have hm : Measurable fun z : ℂ × ℂ ↦ κ₁ z.2 (pdisc ε z.1) :=
    (measurable_kernel_pdisc κ₁ ε).comp measurable_swap
  unfold sliceMass
  rw [lintegral_add_left hm, lintegral_bidisc_symm hm,
    lintegral_bidisc (measurable_kernel_pdisc κ₂ ε)]

/-- `∫ f dm < ∞` is the weighted Blaschke condition of Theorem 2.4. -/
theorem lintegral_sliceMass_lt_top_iff {κ₁ κ₂ : Kernel ℂ ℂ} (h₁ : IsSliceKernel κ₁)
    (h₂ : IsSliceKernel κ₂) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∫⁻ z in (bidisc : Set (ℂ × ℂ)), sliceMass κ₁ κ₂ ε z < ∞ ↔
      (∫⁻ w in disc, ∫⁻ ζ, ENNReal.ofReal (rho ζ ^ 2) ∂κ₁ w) +
        ∫⁻ w in disc, ∫⁻ ζ, ENNReal.ofReal (rho ζ ^ 2) ∂κ₂ w < ∞ := by
  obtain ⟨C, hC⟩ := exists_lintegral_kernel_pdisc_le hε1
  obtain ⟨C', hC'⟩ := exists_lintegral_rho_sq_le hε0
  rw [lintegral_sliceMass h₁ h₂, ENNReal.add_lt_top, ENNReal.add_lt_top]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨(hC' κ₁ h₁).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h),
      (hC' κ₂ h₂).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h')⟩
  · rintro ⟨h, h'⟩
    exact ⟨(hC κ₁ h₁).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h),
      (hC κ₂ h₂).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h')⟩

/-- On the bidisc `Lᵖ ⊆ L¹`. -/
theorem lintegral_lt_top_of_rpow {f : ℂ × ℂ → ℝ≥0∞} {p : ℝ} (hp : 1 ≤ p)
    (h : ∫⁻ z in (bidisc : Set (ℂ × ℂ)), f z ^ p < ∞) :
    ∫⁻ z in (bidisc : Set (ℂ × ℂ)), f z < ∞ := by
  have hv : volume (bidisc : Set (ℂ × ℂ)) < ∞ := by
    rw [← Measure.restrict_apply_univ, volume_restrict_bidisc, ← univ_prod_univ,
      Measure.prod_prod, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top volume_disc_lt_top volume_disc_lt_top
  calc ∫⁻ z in (bidisc : Set (ℂ × ℂ)), f z ≤ ∫⁻ z in (bidisc : Set (ℂ × ℂ)), (1 + f z ^ p) := by
        refine lintegral_mono fun z ↦ ?_
        rcases le_total (f z) 1 with h1 | h1
        · exact h1.trans le_self_add
        · calc f z = f z ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
            _ ≤ f z ^ p := ENNReal.rpow_le_rpow_of_exponent_le h1 hp
            _ ≤ _ := le_add_self
    _ < ∞ := by
        rw [lintegral_add_left measurable_const]
        simpa using ⟨hv, h⟩

end ZB
