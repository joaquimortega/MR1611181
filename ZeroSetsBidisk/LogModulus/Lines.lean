/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import ZeroSetsBidisk.Defs

/-!
# Second Wirtinger derivatives in `ℂ²` and complex lines

* the operators `∂_j`, `∂̄_k` commute on smooth functions;
* `ZB.levi_eq_laplacian_line`: `∑ ξ_j ξ̄_k ∂_j ∂̄_k φ = ¼ Δ_λ [φ(λ, w + c λ)]` for `ξ = (1, c)`.
-/

@[expose] public noncomputable section

open Laplacian InnerProductSpace
open scoped ComplexConjugate Distributions

namespace ZB

/-- The second derivative of `φ`, as a bilinear form. -/
def hess (φ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℂ := fderiv ℝ (fderiv ℝ φ) z

theorem hess_comm {φ : ℂ × ℂ → ℂ} (hφ : ContDiff ℝ 2 φ) (z v w : ℂ × ℂ) :
    hess φ z v w = hess φ z w v :=
  (hφ.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w

theorem hasFDerivAt_fderiv_apply {φ : ℂ × ℂ → ℂ} (hφ : ContDiff ℝ 2 φ) (z w : ℂ × ℂ) :
    HasFDerivAt (fun y ↦ fderiv ℝ φ y w) ((hess φ z).flip w) z := by
  have h : DifferentiableAt ℝ (fderiv ℝ φ) z :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) z
  exact (ContinuousLinearMap.apply ℝ ℂ w).hasFDerivAt.comp z h.hasFDerivAt

/-- The derivative of a combination `a ∂_v φ + b ∂_w φ`. -/
theorem fderiv_comb {φ : ℂ × ℂ → ℂ} (hφ : ContDiff ℝ 2 φ) (z v w u : ℂ × ℂ) (a : ℂ) :
    fderiv ℝ (fun y ↦ (fderiv ℝ φ y v + a * fderiv ℝ φ y w) / 2) z u =
      (hess φ z u v + a * hess φ z u w) / 2 := by
  have h : HasFDerivAt (fun y ↦ (fderiv ℝ φ y v + a * fderiv ℝ φ y w) * (2 : ℂ)⁻¹) _ z :=
    ((hasFDerivAt_fderiv_apply hφ z v).add
      ((hasFDerivAt_fderiv_apply hφ z w).const_mul a)).mul_const (2 : ℂ)⁻¹
  simp only [div_eq_mul_inv]
  rw [h.fderiv]
  simp [mul_comm]
  ring

theorem dz_eq_comb (j : Fin 2) (φ : ℂ × ℂ → ℂ) :
    dz j φ = fun y ↦
      (fderiv ℝ φ y (dir j) + -Complex.I * fderiv ℝ φ y (Complex.I • dir j)) / 2 := by
  ext y; rw [dz]; ring

theorem dzbar_eq_comb (j : Fin 2) (φ : ℂ × ℂ → ℂ) :
    dzbar j φ = fun y ↦ (fderiv ℝ φ y (dir j) + Complex.I * fderiv ℝ φ y (Complex.I • dir j)) / 2 :=
  rfl

/-- `∂_j ∂̄_k φ` in terms of the second derivative. -/
theorem dz_dzbar_eq {φ : ℂ × ℂ → ℂ} (hφ : ContDiff ℝ 2 φ) (j k : Fin 2) (z : ℂ × ℂ) :
    dz j (dzbar k φ) z = (hess φ z (dir j) (dir k) +
      Complex.I * hess φ z (dir j) (Complex.I • dir k) -
      Complex.I * hess φ z (Complex.I • dir j) (dir k) +
      hess φ z (Complex.I • dir j) (Complex.I • dir k)) / 4 := by
  rw [dz, dzbar_eq_comb, fderiv_comb hφ, fderiv_comb hφ]
  linear_combination (-(hess φ z (Complex.I • dir j) (Complex.I • dir k)) / 4) * Complex.I_sq

theorem dz_comm {φ : ℂ × ℂ → ℂ} (hφ : ContDiff ℝ 2 φ) (j k : Fin 2) :
    dz j (dz k φ) = dz k (dz j φ) := by
  ext z
  rw [dz, dz, dz_eq_comb, dz_eq_comb]
  simp only [fderiv_comb hφ]
  rw [hess_comm hφ z (dir j) (dir k), hess_comm hφ z (dir j) (Complex.I • dir k),
    hess_comm hφ z (Complex.I • dir j) (dir k),
    hess_comm hφ z (Complex.I • dir j) (Complex.I • dir k)]
  ring

theorem dzbar_comm {φ : ℂ × ℂ → ℂ} (hφ : ContDiff ℝ 2 φ) (j k : Fin 2) :
    dzbar j (dzbar k φ) = dzbar k (dzbar j φ) := by
  ext z
  rw [dzbar, dzbar, dzbar_eq_comb, dzbar_eq_comb]
  simp only [fderiv_comb hφ]
  rw [hess_comm hφ z (dir j) (dir k), hess_comm hφ z (dir j) (Complex.I • dir k),
    hess_comm hφ z (Complex.I • dir j) (dir k),
    hess_comm hφ z (Complex.I • dir j) (Complex.I • dir k)]
  ring

theorem dz_comm_dzbar {φ : ℂ × ℂ → ℂ} (hφ : ContDiff ℝ 2 φ) (j k : Fin 2) :
    dz j (dzbar k φ) = dzbar k (dz j φ) := by
  ext z
  rw [dz, dzbar, dzbar_eq_comb, dz_eq_comb]
  simp only [fderiv_comb hφ]
  rw [hess_comm hφ z (dir j) (dir k), hess_comm hφ z (dir j) (Complex.I • dir k),
    hess_comm hφ z (Complex.I • dir j) (dir k),
    hess_comm hφ z (Complex.I • dir j) (Complex.I • dir k)]
  ring

/-- The sum `∑ ξ_j ξ̄_k ∂_j ∂̄_k φ` for `ξ = (1, c)`. -/
def levi (c : ℂ) (φ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  dz 0 (dzbar 0 φ) z + conj c * dz 0 (dzbar 1 φ) z + c * dz 1 (dzbar 0 φ) z +
    c * conj c * dz 1 (dzbar 1 φ) z

theorem levi_eq_hess {φ : ℂ × ℂ → ℂ} (hφ : ContDiff ℝ 2 φ) (c : ℂ) (z : ℂ × ℂ) :
    levi c φ z =
      (hess φ z (1, c) (1, c) + hess φ z (Complex.I, Complex.I * c) (Complex.I, Complex.I * c)) /
        4 := by
  obtain ⟨x, y, rfl⟩ : ∃ x y : ℝ, c = x + y * Complex.I :=
    ⟨c.re, c.im, (Complex.re_add_im c).symm⟩
  have h1 : ((1, x + y * Complex.I) : ℂ × ℂ) = dir 0 + x • dir 1 + y • Complex.I • dir 1 := by
    ext <;> simp [dir]
  have h2 : ((Complex.I, Complex.I * (x + y * Complex.I)) : ℂ × ℂ) =
      Complex.I • dir 0 + x • Complex.I • dir 1 - y • dir 1 := by
    ext
    · simp [dir]
    · simp only [dir, Fin.isValue, one_ne_zero, ↓reduceIte, Prod.smul_mk, Prod.snd_add,
        Prod.snd_sub, smul_zero, smul_eq_mul, Complex.real_smul, mul_one]
      linear_combination (y : ℂ) * Complex.I_sq
  rw [levi]
  simp only [dz_dzbar_eq hφ]
  rw [h1, h2]
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, Complex.real_smul,
    map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [hess_comm hφ z (dir 1) (dir 0), hess_comm hφ z (dir 1) (Complex.I • dir 0),
    hess_comm hφ z (Complex.I • dir 1) (dir 0),
    hess_comm hφ z (Complex.I • dir 1) (Complex.I • dir 0),
    hess_comm hφ z (Complex.I • dir 1) (dir 1),
    hess_comm hφ z (Complex.I • dir 0) (dir 0)]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- `∑ ξ_j ξ̄_k ∂_j ∂̄_k φ = ¼ Δ_λ [φ(λ, w + c λ)]` for `ξ = (1, c)`. -/
theorem levi_eq_laplacian_line {φ : ℂ × ℂ → ℂ} (hφ : ContDiff ℝ 2 φ) (c w l : ℂ) :
    levi c φ (l, w + c * l) = Δ (fun s : ℂ ↦ φ (s, w + c * s)) l / 4 := by
  have key (v : ℂ) : iteratedFDeriv ℝ 2 (fun s : ℂ ↦ φ (s, w + c * s)) l ![v, v] =
      hess φ (l, w + c * l) (v, c * v) (v, c * v) := by
    let L : ℂ →L[ℝ] ℂ × ℂ :=
      (ContinuousLinearMap.id ℝ ℂ).prod (c • ContinuousLinearMap.id ℝ ℂ)
    have hA (s : ℂ) : HasFDerivAt (fun s : ℂ ↦ ((s, w + c * s) : ℂ × ℂ)) L s :=
      (hasFDerivAt_id s).prodMk (((hasFDerivAt_id s).const_smul c).const_add w)
    have h1 : fderiv ℝ (fun s : ℂ ↦ φ (s, w + c * s)) =
        fun s ↦ (fderiv ℝ φ (s, w + c * s)).comp L := by
      ext1 s
      exact (((hφ.differentiable (by norm_num)) _).hasFDerivAt.comp s (hA s)).fderiv
    have h2 : HasFDerivAt (fun s ↦ fderiv ℝ φ (s, w + c * s))
        ((hess φ (l, w + c * l)).comp L) l :=
      ((((hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) _).hasFDerivAt).comp
        l (hA l)
    have h3 : HasFDerivAt (fun s ↦ (fderiv ℝ φ (s, w + c * s)).comp L) _ l :=
      ((ContinuousLinearMap.compL ℝ ℂ (ℂ × ℂ) ℂ).flip L).hasFDerivAt.comp l h2
    rw [iteratedFDeriv_two_apply, h1, h3.fderiv]
    simp [L]
  rw [levi_eq_hess hφ, laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [key, mul_one, mul_comm c Complex.I]

end ZB
