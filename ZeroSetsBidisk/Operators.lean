/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.Operators.ForelliRudin
import TauCeti.MeasureTheory.Integral.SchurTest
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Schur's lemma and the positive operators

* `lemma26`: Lemma 2.6 of the paper (Schur's test with a weight).
* `lintegral_bKer_rpow_le`: `g ↦ ∫ b(w, ·) g(w) dm(w)` is bounded on `Lᵖ(D)`, `1 ≤ p < ∞`.
* `lintegral_pKer_rpow_le`: `g ↦ ∫ |1 - w̄ ·|⁻² g(w) dm(w)` is bounded on `Lᵖ(D)`, `1 < p < ∞`.
* `lintegral_average_rpow_le`: averages over pseudohyperbolic discs are bounded on `Lᵖ(D)`.
* `lintegral_rpow_prod_fst_le`, `lintegral_rpow_prod_snd_le`: operators acting on one of two
  variables.
* `lintegral_le_of_le_average`, `lintegral_near_rpow_le`: the two abstract steps (sub-mean value
  plus Fubini; Hölder plus Fubini twice) in the estimates of potentials, pp. 113-116.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal ComplexConjugate

namespace ZB

/-! ## Lemma 2.6 -/

/-- **Lemma 2.6** (Schur). -/
theorem lemma26 {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {K : X → X → ℝ≥0∞}
    (hK : Measurable (Function.uncurry K)) {p q : ℝ} (hpq : p.HolderConjugate q) {C : ℝ≥0∞}
    {h : X → ℝ≥0∞} (hh : Measurable h) (hh0 : ∀ x, h x ≠ 0) (hh1 : ∀ x, h x ≠ ∞)
    (h₁ : ∀ᵐ x ∂μ, ∫⁻ y, K x y * h y ^ q ∂μ ≤ C * h x ^ q)
    (h₂ : ∀ᵐ y ∂μ, ∫⁻ x, K x y * h x ^ p ∂μ ≤ C * h y ^ p) {f : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) :
    ∫⁻ x, (∫⁻ y, K x y * f y ∂μ) ^ p ∂μ ≤ C ^ p * ∫⁻ x, f x ^ p ∂μ := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hKx : ∀ x, Measurable (K x) := fun x ↦ hK.comp measurable_prodMk_left
  have hKy : ∀ y, Measurable fun x ↦ K x y := fun y ↦ hK.comp measurable_prodMk_right
  have hhi : ∀ y, h y * (h y)⁻¹ = 1 := fun y ↦ ENNReal.mul_inv_cancel (hh0 y) (hh1 y)
  have hφ : AEMeasurable (fun y ↦ (f y * (h y)⁻¹) ^ p) μ :=
    (hf.mul hh.inv.aemeasurable).pow_const p
  -- Hölder's inequality for fixed `x`
  have step1 : ∀ᵐ x ∂μ, (∫⁻ y, K x y * f y ∂μ) ^ p ≤
      C ^ (p / q) * ∫⁻ y, h x ^ p * (K x y * (f y * (h y)⁻¹) ^ p) ∂μ := by
    filter_upwards [h₁] with x hx
    have e1 : ∫⁻ y, K x y * f y ∂μ =
        ∫⁻ y, ((fun y ↦ K x y ^ (1 / p) * (f y * (h y)⁻¹)) *
          fun y ↦ K x y ^ (1 / q) * h y) y ∂μ := by
      refine lintegral_congr fun y ↦ ?_
      have e : K x y ^ (1 / p) * K x y ^ (1 / q) = K x y := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
          hpq.one_div_add_one_div, div_one, ENNReal.rpow_one]
      calc K x y * f y = (K x y ^ (1 / p) * K x y ^ (1 / q)) * f y * (h y * (h y)⁻¹) := by
            rw [e, hhi, mul_one]
        _ = _ := by simp only [Pi.mul_apply]; ring
    have e2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
      (f := fun y ↦ K x y ^ (1 / p) * (f y * (h y)⁻¹)) (g := fun y ↦ K x y ^ (1 / q) * h y)
      (((hKx x).pow_const _).aemeasurable.mul (hf.mul hh.inv.aemeasurable))
      (((hKx x).pow_const _).mul hh).aemeasurable
    rw [← e1] at e2
    have e3 : ∀ y, (K x y ^ (1 / p) * (f y * (h y)⁻¹)) ^ p = K x y * (f y * (h y)⁻¹) ^ p :=
      fun y ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div,
          inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
    have e4 : ∀ y, (K x y ^ (1 / q) * h y) ^ q = K x y * h y ^ q := fun y ↦ by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, one_div,
        inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one]
    simp only [e3, e4] at e2
    calc (∫⁻ y, K x y * f y ∂μ) ^ p
        ≤ ((∫⁻ y, K x y * (f y * (h y)⁻¹) ^ p ∂μ) ^ (1 / p) * (C * h x ^ q) ^ (1 / q)) ^ p := by
          refine ENNReal.rpow_le_rpow (e2.trans ?_) hp0.le
          gcongr
      _ = C ^ (p / q) * (h x ^ p * ∫⁻ y, K x y * (f y * (h y)⁻¹) ^ p ∂μ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one,
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            show 1 / q * p = p / q by ring, show q * (p / q) = p by field_simp]
          ring
      _ = _ := by
          have hm : AEMeasurable (fun y ↦ K x y * (f y * (h y)⁻¹) ^ p) μ :=
            (hKx x).aemeasurable.mul hφ
          rw [lintegral_const_mul'' _ hm]
  have hjoint : AEMeasurable (Function.uncurry fun x y ↦
      h x ^ p * (K x y * (f y * (h y)⁻¹) ^ p)) (μ.prod μ) :=
    ((hh.comp measurable_fst).pow_const p).aemeasurable.mul (hK.aemeasurable.mul
      hφ.comp_snd)
  calc ∫⁻ x, (∫⁻ y, K x y * f y ∂μ) ^ p ∂μ
      ≤ ∫⁻ x, C ^ (p / q) * ∫⁻ y, h x ^ p * (K x y * (f y * (h y)⁻¹) ^ p) ∂μ ∂μ :=
        lintegral_mono_ae step1
    _ = C ^ (p / q) * ∫⁻ y, ∫⁻ x, h x ^ p * (K x y * (f y * (h y)⁻¹) ^ p) ∂μ ∂μ := by
        have hm : AEMeasurable (fun x ↦ ∫⁻ y, h x ^ p * (K x y * (f y * (h y)⁻¹) ^ p) ∂μ) μ :=
          hjoint.lintegral_prod_right'
        rw [lintegral_const_mul'' _ hm, lintegral_lintegral_swap hjoint]
    _ ≤ C ^ (p / q) * ∫⁻ y, C * f y ^ p ∂μ := by
        gcongr 1
        refine lintegral_mono_ae ?_
        filter_upwards [h₂] with y hy
        calc ∫⁻ x, h x ^ p * (K x y * (f y * (h y)⁻¹) ^ p) ∂μ
            = (∫⁻ x, K x y * h x ^ p ∂μ) * (f y * (h y)⁻¹) ^ p := by
              have hm : Measurable fun x ↦ K x y * h x ^ p := (hKy y).mul (hh.pow_const p)
              rw [← lintegral_mul_const _ hm]
              exact lintegral_congr fun x ↦ by ring
          _ ≤ C * h y ^ p * (f y * (h y)⁻¹) ^ p := by gcongr
          _ = C * f y ^ p := by
              rw [mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
                show h y * (f y * (h y)⁻¹) = f y * (h y * (h y)⁻¹) by ring, hhi, mul_one]
    _ = C ^ p * ∫⁻ x, f x ^ p ∂μ := by
        rw [lintegral_const_mul'' _ (hf.pow_const p), ← mul_assoc]
        congr 1
        nth_rw 2 [← ENNReal.rpow_one C]
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) zero_le_one]
        congr 1
        have := hpq.sub_one_mul_conj
        field_simp
        linarith

/-! ## Operators acting on one of two variables -/

/-- An operator bounded on `Lᵖ(μ)`, acting on the first variable, is bounded on `Lᵖ(μ × ν)`.
No measurability of the image is needed. -/
theorem lintegral_rpow_prod_fst_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {T : (X → ℝ≥0∞) → X → ℝ≥0∞} {p : ℝ}
    {C : ℝ≥0∞} (hT : ∀ g, AEMeasurable g μ → ∫⁻ x, T g x ^ p ∂μ ≤ C * ∫⁻ x, g x ^ p ∂μ)
    {G : X × Y → ℝ≥0∞} (hG : AEMeasurable G (μ.prod ν)) :
    ∫⁻ z, T (fun x ↦ G (x, z.2)) z.1 ^ p ∂μ.prod ν ≤ C * ∫⁻ z, G z ^ p ∂μ.prod ν := by
  have hG' : AEMeasurable (fun z : Y × X ↦ G z.swap) (ν.prod μ) :=
    hG.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving
  calc _ = ∫⁻ z, T (fun x ↦ G (x, z.1)) z.2 ^ p ∂ν.prod μ :=
        (lintegral_prod_swap fun z ↦ T (fun x ↦ G (x, z.2)) z.1 ^ p).symm
    _ ≤ ∫⁻ y, ∫⁻ x, T (fun x ↦ G (x, y)) x ^ p ∂μ ∂ν := lintegral_prod_le _
    _ ≤ ∫⁻ y, C * ∫⁻ x, G (x, y) ^ p ∂μ ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [hG'.prodMk_left] with y hy using hT _ hy
    _ = C * ∫⁻ z, G z ^ p ∂μ.prod ν := by
        have hm : AEMeasurable (fun y ↦ ∫⁻ x, G (x, y) ^ p ∂μ) ν :=
          (hG'.pow_const p).lintegral_prod_right'
        rw [lintegral_const_mul'' _ hm,
          lintegral_prod_symm _ (hG.pow_const p)]

/-- An operator bounded on `Lᵖ(ν)`, acting on the second variable, is bounded on `Lᵖ(μ × ν)`. -/
theorem lintegral_rpow_prod_snd_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {T : (Y → ℝ≥0∞) → Y → ℝ≥0∞} {p : ℝ}
    {C : ℝ≥0∞} (hT : ∀ g, AEMeasurable g ν → ∫⁻ y, T g y ^ p ∂ν ≤ C * ∫⁻ y, g y ^ p ∂ν)
    {G : X × Y → ℝ≥0∞} (hG : AEMeasurable G (μ.prod ν)) :
    ∫⁻ z, T (fun y ↦ G (z.1, y)) z.2 ^ p ∂μ.prod ν ≤ C * ∫⁻ z, G z ^ p ∂μ.prod ν := by
  calc _ ≤ ∫⁻ x, ∫⁻ y, T (fun y ↦ G (x, y)) y ^ p ∂ν ∂μ := lintegral_prod_le _
    _ ≤ ∫⁻ x, C * ∫⁻ y, G (x, y) ^ p ∂ν ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hG.prodMk_left] with x hx using hT _ hx
    _ = C * ∫⁻ z, G z ^ p ∂μ.prod ν := by
        have hm : AEMeasurable (fun x ↦ ∫⁻ y, G (x, y) ^ p ∂ν) μ :=
          (hG.pow_const p).lintegral_prod_right'
        rw [lintegral_const_mul'' _ hm,
          lintegral_prod _ (hG.pow_const p)]

/-! ## Two abstract estimates for potentials -/

/-- If `K(ζ)` is dominated by an average of `k` over the fibre `E_ζ`, then
`∫ K dμ ≤ C ∫ k(η) μ(E^η) dm(η)` (Fubini's theorem, p. 113). -/
theorem lintegral_le_of_le_average {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {m : Measure Y} [SFinite μ] [SFinite m] {E : Set (X × Y)}
    (hE : MeasurableSet E) {K : X → ℝ≥0∞} {k : Y → ℝ≥0∞} (hk : Measurable k) {C : ℝ≥0∞}
    (h : ∀ᵐ ζ ∂μ, K ζ ≤ C * ∫⁻ η, E.indicator (fun x ↦ k x.2) (ζ, η) ∂m) :
    ∫⁻ ζ, K ζ ∂μ ≤ C * ∫⁻ η, k η * μ {ζ | (ζ, η) ∈ E} ∂m := by
  have hm : Measurable (E.indicator fun x : X × Y ↦ k x.2) :=
    (hk.comp measurable_snd).indicator hE
  calc _ ≤ ∫⁻ ζ, C * ∫⁻ η, E.indicator (fun x ↦ k x.2) (ζ, η) ∂m ∂μ := lintegral_mono_ae h
    _ = C * ∫⁻ η, ∫⁻ ζ, E.indicator (fun x ↦ k x.2) (ζ, η) ∂μ ∂m := by
        rw [lintegral_const_mul _ hm.lintegral_prod_right', lintegral_lintegral_swap]
        exact hm.aemeasurable
    _ = _ := by
        congr 1
        refine lintegral_congr fun η ↦ ?_
        have hS : MeasurableSet {ζ | (ζ, η) ∈ E} := measurable_prodMk_right hE
        rw [← lintegral_indicator_const hS]
        rfl

/-- One step of `lintegral_near_rpow_le`, for fixed `ζ`. -/
theorem lintegral_fiber_le {X : Type*} [MeasurableSpace X] {m : Measure X} {S : Set X}
    (hS : MeasurableSet S) {a b f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) {C : ℝ≥0∞} (hab : ∀ z ∈ S, ∀ η ∈ S, a z ≤ b η)
    (h : ∫⁻ z in S, f z ∂m ≤ C * ∫⁻ η in S, g η ∂m) :
    ∫⁻ z in S, a z * f z ∂m ≤ C * ∫⁻ η in S, b η * g η ∂m := by
  set M := ⨅ η ∈ S, b η
  calc _ ≤ ∫⁻ z in S, M * f z ∂m := by
        refine setLIntegral_mono' hS fun z hz ↦ ?_
        gcongr
        exact le_iInf₂ fun η hη ↦ hab z hz η hη
    _ ≤ M * (C * ∫⁻ η in S, g η ∂m) := by rw [lintegral_const_mul _ hf]; gcongr
    _ = C * ∫⁻ η in S, M * g η ∂m := by rw [lintegral_const_mul _ hg]; ring
    _ ≤ _ := by
        gcongr 1
        refine setLIntegral_mono' hS fun η hη ↦ ?_
        gcongr
        exact iInf₂_le η hη

/-- The local part of a potential (Hölder's inequality, and Fubini's theorem twice; pp. 114-116).
`E'` and `E` are neighbourhoods of the diagonal, `E'` much smaller than `E`; `v` is a weight. -/
theorem lintegral_near_rpow_le {X : Type*} [MeasurableSpace X] {μ m : Measure X} [SFinite μ]
    [SFinite m] {E' E : Set (X × X)} (hE' : MeasurableSet E') (hE : MeasurableSet E)
    {L : X × X → ℝ≥0∞} (hL : Measurable L) {v : X → ℝ≥0∞} (hv : Measurable v) {p : ℝ}
    (hp : 1 ≤ p) {C : ℝ≥0∞}
    (hsub : ∀ ζ z η, (ζ, z) ∈ E' → (ζ, η) ∈ E' → {x | (x, z) ∈ E'} ⊆ {x | (x, η) ∈ E})
    (hC : ∀ ζ, ∫⁻ z in {z | (ζ, z) ∈ E'}, (v z * L (ζ, z)) ^ p ∂m ≤
      C * ∫⁻ η in {η | (ζ, η) ∈ E'}, v η ^ p ∂m) :
    ∫⁻ z, (v z * ∫⁻ ζ in {ζ | (ζ, z) ∈ E'}, L (ζ, z) ∂μ) ^ p ∂m ≤
      C * ∫⁻ z, (v z * μ {x | (x, z) ∈ E}) ^ p ∂m := by
  have hp0 : 0 ≤ p := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  set a : X → ℝ≥0∞ := fun z ↦ μ {x | (x, z) ∈ E'} ^ (p - 1)
  set b : X → ℝ≥0∞ := fun z ↦ μ {x | (x, z) ∈ E} ^ (p - 1)
  have ha : Measurable a := (measurable_measure_prodMk_right hE').pow_const _
  have hb : Measurable b := (measurable_measure_prodMk_right hE).pow_const _
  set Φ : X × X → ℝ≥0∞ := E'.indicator fun x ↦ a x.2 * (v x.2 * L x) ^ p with hΦ
  set Ψ : X × X → ℝ≥0∞ := E'.indicator fun x ↦ b x.2 * v x.2 ^ p with hΨ
  have hΦm : Measurable Φ := Measurable.indicator (by fun_prop) hE'
  have hΨm : Measurable Ψ := Measurable.indicator (by fun_prop) hE'
  have hEz : ∀ z, MeasurableSet {ζ | (ζ, z) ∈ E'} := fun z ↦ measurable_prodMk_right hE'
  have hEζ : ∀ ζ, MeasurableSet {z | (ζ, z) ∈ E'} := fun ζ ↦ measurable_prodMk_left hE'
  have step1 : ∀ z, (v z * ∫⁻ ζ in {ζ | (ζ, z) ∈ E'}, L (ζ, z) ∂μ) ^ p ≤ ∫⁻ ζ, Φ (ζ, z) ∂μ := by
    intro z
    have hLz : Measurable fun ζ ↦ L (ζ, z) := hL.comp measurable_prodMk_right
    have e : ∀ ζ, Φ (ζ, z) = {ζ | (ζ, z) ∈ E'}.indicator
        (fun ζ ↦ a z * (v z * L (ζ, z)) ^ p) ζ := fun ζ ↦ rfl
    simp only [e]
    rw [lintegral_indicator (hEz z), lintegral_const_mul _ ((hLz.const_mul _).pow_const p),
      ← lintegral_const_mul _ hLz]
    refine (TauCeti.rpow_lintegral_le_measure_univ_rpow_mul hp).trans_eq ?_
    rw [Measure.restrict_apply_univ]
  have step2 : ∀ ζ, ∫⁻ z, Φ (ζ, z) ∂m ≤ C * ∫⁻ η, Ψ (ζ, η) ∂m := by
    intro ζ
    have e1 : ∀ z, Φ (ζ, z) = {z | (ζ, z) ∈ E'}.indicator
        (fun z ↦ a z * (v z * L (ζ, z)) ^ p) z := fun z ↦ rfl
    have e2 : ∀ z, Ψ (ζ, z) = {z | (ζ, z) ∈ E'}.indicator (fun z ↦ b z * v z ^ p) z := fun z ↦ rfl
    simp only [e1, e2]
    rw [lintegral_indicator (hEζ ζ), lintegral_indicator (hEζ ζ)]
    exact lintegral_fiber_le (hEζ ζ)
      ((hv.mul (hL.comp measurable_prodMk_left)).pow_const p) (hv.pow_const p)
      (fun z hz η hη ↦ ENNReal.rpow_le_rpow (measure_mono (hsub ζ z η hz hη)) hp1) (hC ζ)
  have step3 : ∀ η, ∫⁻ ζ, Ψ (ζ, η) ∂μ ≤ (v η * μ {x | (x, η) ∈ E}) ^ p := by
    intro η
    have e : ∀ ζ, Ψ (ζ, η) = {ζ | (ζ, η) ∈ E'}.indicator (fun _ ↦ b η * v η ^ p) ζ := fun ζ ↦ rfl
    simp only [e]
    rw [lintegral_indicator_const (hEz η), ENNReal.mul_rpow_of_nonneg _ _ hp0]
    have h1 : μ {ζ | (ζ, η) ∈ E'} ≤ μ {ζ | (ζ, η) ∈ E} :=
      measure_mono fun x hx ↦ hsub x η η hx hx hx
    calc _ ≤ b η * v η ^ p * μ {ζ | (ζ, η) ∈ E} := by gcongr
      _ = v η ^ p * (μ {ζ | (ζ, η) ∈ E} ^ (p - 1) * μ {ζ | (ζ, η) ∈ E} ^ (1 : ℝ)) := by
          rw [ENNReal.rpow_one]; ring
      _ = _ := by rw [← ENNReal.rpow_add_of_nonneg _ _ hp1 zero_le_one, sub_add_cancel]
  calc _ ≤ ∫⁻ z, ∫⁻ ζ, Φ (ζ, z) ∂μ ∂m := lintegral_mono step1
    _ = ∫⁻ ζ, ∫⁻ z, Φ (ζ, z) ∂m ∂μ :=
        lintegral_lintegral_swap (f := fun z ζ ↦ Φ (ζ, z))
          (hΦm.comp measurable_swap).aemeasurable
    _ ≤ ∫⁻ ζ, C * ∫⁻ η, Ψ (ζ, η) ∂m ∂μ := lintegral_mono step2
    _ = C * ∫⁻ η, ∫⁻ ζ, Ψ (ζ, η) ∂μ ∂m := by
        rw [lintegral_const_mul _ hΨm.lintegral_prod_right',
          lintegral_lintegral_swap (f := fun ζ η ↦ Ψ (ζ, η)) hΨm.aemeasurable]
    _ ≤ _ := by gcongr with η; exact step3 η

end ZB
