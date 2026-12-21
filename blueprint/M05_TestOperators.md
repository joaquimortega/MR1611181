# M05 TestOperators (`ZeroSetsBidisk/TestOperators.lean`, folder `TestOperators/`)

Depends on: M04; Tau Ceti (`Complex.locallyIntegrable_inv`, `planarNewtonianKernel`, Cauchy-Pompeiu).
Provides: (O1), (O3), (O4) for `opFst` and `opSnd`, and the bound of `∂₀Mφ`.
**Status: every declaration is proved (no `sorry`; axioms propext, Classical.choice, Quot.sound).**

## Overview, and differences from README §2
M = `opFst kerM`, H = `opFst kerH`, T = `opFst tKer`, T̄ = `opFst kerTbar`; index 1 for `opSnd`.
* m = L + S: L is a convolution in the first variable, S is smooth on D×D. No near/far splitting is needed.
* (O4) is proved by integration by parts and the identity ∂̄_ζ∂_w S = -∂_w t of M04, not by the maximum principle. So (O3), (O4)
  do not depend on the decay estimates.
* Of (O2) only |∂₀Mφ| ≤ Cρ₀ is needed (§4).

## 1. `Basic.lean`
Classes: `SuppFst K F` (F ∈ C^∞(D²) and F(w,ζ₂) = 0 for w ∉ K, ζ₂ ∈ D), `SuppSnd K F` (:= `SuppFst K (F ∘ Prod.swap)`),
`FstCompact F` (∃ compact K ⊆ D), `SndCompact F`. No condition on F is imposed for ζ₂ ∉ D. Closed under `dz j`, `dzbar j`, `star`
(conjugation), and satisfied by test functions (`exists_suppFst_suppSnd` gives one K for both variables).

Calculus: `dz_congr`, `dzbar_congr` (equality on D² suffices), `contDiffOn_dz`, `contDiffOn_dzbar`, `contDiffAt_two`, `dz_conj`, `dzbar_conj`, slices (`dz_zero_eq_slice`); the commutations
of the derivatives and the exchange of the coordinates are in `Calculus.lean`.

Operators: `opSnd_eq` (`opSnd k F ζ = opFst k (F ∘ swap) ζ.swap`, by `rfl`), `conj_opFst`, `conj_opSnd`, `opFst_congr`.

Parameters: `contDiffOn_integral_param`, `hasFDerivAt_integral_param`: p ↦ ∫ g(p,w) dm(w) for g smooth on s×ℂ, supported in w ∈ k compact.
Proof: this is the convolution of the constant 1 with g(p,·) at 0; use Mathlib's `contDiffOn_convolution_right_with_param` and
`hasFDerivAt_convolution_right_with_param`.

Kernels k smooth on D×D: `contDiffOn_opFst_of_smooth`; `dz_zero_opFst_of_smooth` (∂₀, ∂̄₀ fall on k, whose derivatives are given by
`HasWirtAt`); `dz_one_opFst_of_smooth` (∂₁, ∂̄₁ fall on F).

`integral_mul_dz`: ∫κ ∂f = -∫∂κ f, ∫κ ∂̄f = -∫∂̄κ f, f = F(·,ζ₂), κ smooth on D; from Mathlib's
`integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`, which only needs κ differentiable on `tsupport f` ⊆ K.

## 2. `LogKernel.lean`
`logKernel z` = (1/π)log|z|² = -4·`TauCeti.planarNewtonianKernel z`.
* `integral_logKernel_mul_dz₁`: ∫L(ζ-w)∂f(w) = (1/π)∫f(w)/(ζ-w). For real f this is
  `HasCompactSupport.pi_inv_smul_integral_sub_inv_smul_eq_fderiv_planarNewtonianKernel_convolution`; then f = Re f + i Im f.
* `integral_inv_mul_dzbar₁`: (1/π)∫∂̄f(w)/(ζ-w) = f(ζ), Cauchy-Pompeiu (Tau Ceti).
* `contDiffOn_opFst_kerL`, `fderiv_opFst_kerL`, `dz_opFst_kerL`: the operator with kernel L is smooth and commutes with all ∂_j, ∂̄_j
  (partial convolution with parameter ζ₂).
* `opFst_kerL_dz`, `opFst_kerL_dz_dzbar`: L∂₀F = (1/π)∫F(w,ζ₂)/(ζ₁-w), L∂₀∂̄₀F = F.

## 3. `Identities.lean`, for `FstCompact F` and ζ ∈ D²
| Fact | Lemma | Proof |
|---|---|---|
| (O1) smooth | `contDiffOn_opFst_{kerM,kerH,tKer,kerTbar}`, `contDiffOn_opSnd` | L + smooth kernel |
| (O1) ∂₁, ∂̄₁ commute | `dz_one_opFst_{kerM,kerH,tKer,kerTbar}` | same |
| (O3) ∂₀∂̄₀MF = F-HF | `dz_dzbar_opFst_kerM`, `dzbar_dz_opFst_kerM` | L∂̄₀∂₀F = F, ∂̄_ζ∂_ζS = -h |
| (O3) M∂₀∂̄₀F = F | `opFst_kerM_dz_dzbar` | L-part is F; S-part 0 since S(ζ,·) is harmonic |
| (O3) H∂₀∂̄₀F = 0 | `opFst_kerH_dz_dzbar` | H∂₀ = Q∂₀, Q∂̄₀ = 0 |
| (O4) H∂₀F = ∂₀T∂₀F | `opFst_kerH_dz_eq` | h - q antiholomorphic in w, ∂_ζt = q |
| (O4) T∂̄₀F = 0, T̄∂₀F = 0 | `opFst_tKer_dzbar`, `opFst_kerTbar_dz` | t(ζ,·) holomorphic |
| (O4) ∂̄₀M∂₀F = F-T∂₀F | `dzbar_opFst_kerM_dz` | M∂₀F = L∂₀F - ∫∂_wS F; ∂̄_ζ∂_wS = -∂_wt |
| (O4) ∂₀M∂̄₀F = F-T̄∂̄₀F | `dz_opFst_kerM_dzbar` | conjugate |

`integrable_opFst_of_smooth`: integrability of the integrands. For `opSnd` and `SndCompact F`, by
exchange of the coordinates: `dz_zero_opSnd_{kerM,tKer,kerTbar}`, `opSnd_kerM_dz_dzbar`, `opSnd_tKer_dzbar`, `opSnd_kerTbar_dz`,
`dz_opSnd_kerM_dzbar`.

## 4. `Decay.lean`: the one boundary estimate used
`exists_integral_inv_norm_le`: sup_{z∈D} ∫_D|z-w|⁻¹dm(w) < ∞. `dzM` = ∂_ζm, `dz_zero_opFst_kerM_eq`: ∂₀MF = ∫dzM F.
`exists_norm_dzM_le`: |∂_ζm| ≤ Cρ²(1+|ζ-w|⁻¹) for w ∈ K. `exists_norm_dz_opFst_kerM_le`: |∂₀Mφ| ≤ Cρ₀ for a test function φ.
The other decay estimates (O2) are not needed: M09 bounds the kernels itself (`KernelDecay`), and they were removed in the quality pass.

## NOTEBOOK candidates
* The remark of p. 111 "t(ζ,z) = 0 when |ζ| = 1", used for Stokes' theorem, is replaced by |t| ≤ Cρ² and extended closedness, so no
  regularity of Θ up to the boundary is needed.

## Requests
None.
