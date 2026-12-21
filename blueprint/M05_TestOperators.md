# M05 TestOperators (`ZeroSetsBidisk/TestOperators.lean`, folder `TestOperators/`)

Depends on: M04; Tau Ceti (`Complex.locallyIntegrable_inv`, `planarNewtonianKernel`, Cauchy-Pompeiu).
Provides: (O1)-(O4) for `opFst` and `opSnd`, the function `mixedG` and its bounds.
**Status: every declaration is proved (no `sorry`; axioms propext, Classical.choice, Quot.sound).**

## Overview, and differences from README §2
M = `opFst kerM`, H = `opFst kerH`, T = `opFst tKer`, T̄ = `opFst kerTbar`; index 1 for `opSnd`.
* m = L + S: L is a convolution in the first variable, S is smooth on D×D. No near/far splitting is needed.
* (O4) is proved by integration by parts and the identity ∂̄_ζ∂_w S = -∂_w t of M04, not by the maximum principle. So (O3), (O4)
  do not depend on the decay estimates.
* (O2) holds with **sup |F(·,ζ₂)| only**, uniformly for all ζ ∈ D²; no derivative of F and no neighbourhood of K are needed,
  because ∂₀MF = ∫ ∂_ζm(ζ₁,w) F(w,ζ₂) dm(w) with ∂_ζm = (ρ²/π)u²/(ζ-w) - t̄.

## 1. `Basic.lean`
Classes: `SuppFst K F` (F ∈ C^∞(D²) and F(w,ζ₂) = 0 for w ∉ K, ζ₂ ∈ D), `SuppSnd K F` (:= `SuppFst K (F ∘ Prod.swap)`),
`FstCompact F` (∃ compact K ⊆ D), `SndCompact F`. No condition on F is imposed for ζ₂ ∉ D. Closed under `dz j`, `dzbar j`, `star`
(conjugation), and satisfied by test functions (`exists_suppFst_suppSnd` gives one K for both variables).

Calculus: `dz_congr`, `dzbar_congr` (equality on D² suffices), `contDiffOn_dz`, `contDiffOn_dzbar`, `dz_dz_comm`, `dz_dzbar_comm`,
`dzbar_dzbar_comm`, `dz_conj`, `dzbar_conj`, exchange of the coordinates (`dz_one_eq` etc.), slices (`dz_zero_eq_slice`).

Operators: `opSnd_eq` (`opSnd k F ζ = opFst k (F ∘ swap) ζ.swap`, by `rfl`), `conj_opFst`, `conj_opSnd`, `opFst_congr`, `opSnd_congr`.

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

`integrable_opFst_of_smooth`, `integrable_opFst_kerM`: integrability of the integrands. For `opSnd` and `SndCompact F`, by
exchange of the coordinates: `dz_zero_opSnd_{kerM,tKer,kerTbar}`, `dz_dzbar_opSnd_kerM`, `opSnd_kerM_dz_dzbar`, `opSnd_kerH_dz_dzbar`,
`opSnd_kerH_dz_eq`, `opSnd_tKer_dzbar`, `opSnd_kerTbar_dz`, `dzbar_opSnd_kerM_dz`, `dz_opSnd_kerM_dzbar`.

## 4. `Decay.lean` (O2)
`exists_integral_inv_norm_le`: sup_{z∈D} ∫_D|z-w|⁻¹dm(w) < ∞. `KernelBounds K C`: for w ∈ K, ζ ∈ D,
|m| ≤ Cρ³(1+|ζ-w|⁻¹), |∂_ζm| ≤ Cρ²(1+|ζ-w|⁻¹), |h|, |q|, |∂̄_ζt| ≤ Cρ, |t| ≤ Cρ² (`exists_kernelBounds`, C = 20B⁴; for m use
1+log(d²/r²) ≤ 4(1+1/r), d ≤ 2). `exists_lintegral_kernel_le`: ∫_K|m(ζ,w)|dm(w) ≤ Cρ³, ∫_K|h| ≤ Cρ, ∫_K|t| ≤ Cρ² (Fubini).

`DecayBound K C n T`: |T F(ζ)| ≤ C ρ(ζ₁)ⁿ A for all `SuppFst K F`, ζ ∈ D², A ≥ sup_{w∈D}|F(w,ζ₂)| (same ζ₂, so A may depend on ζ₂).
`exists_hasDecay : ∃ C, HasDecay K C` with the fields (n in parentheses): `opFst_kerM` (3), `dz_opFst_kerM`, `dzbar_opFst_kerM` (2),
`dz_dzbar_opFst_kerM` (1, for ∂₀∂̄₀MF - F), `opFst_kerH` (1), `opFst_tKer`, `opFst_kerTbar` (2), `dz_opFst_tKer`, `dzbar_opFst_tKer` (1).
For `opSnd`: `HasDecay.opSnd_{kerM,kerH,tKer,kerTbar}`, `HasDecay.dz_opSnd_kerM`, `HasDecay.dzbar_opSnd_kerM`; in general `DecayBound.snd`.

For a test function φ:
* `exists_opFst_kerM_bounds`: |Mφ| ≤ Cρ₀³, |∂₀Mφ|, |∂̄₀Mφ| ≤ Cρ₀², |∂₀∂̄₀Mφ| ≤ C;
* `exists_product_bounds`: |H₀M₁φ| ≤ Cρ₀ρ₁³, |T₀T̄₁φ|, |T̄₀T₁φ| ≤ Cρ₀²ρ₁²;
* `mixedG φ` = G = T₀∂₀M₁∂̄₁φ: `contDiffOn_mixedG`, `dz_zero_mixedG` (∂₀G = H₀M₁∂₀∂̄₁φ), `dz_one_mixedG`
  (∂₁G = T₀∂₀φ - T₀T̄₁∂₀∂̄₁φ), and `exists_mixedG_bounds`: |G| ≤ Cρ₀²ρ₁³, |∂₁G| ≤ Cρ₀²ρ₁², |∂₀G| ≤ Cρ₀ρ₁³.

## 5. Use in the four cases of README §2 (for author D)
Apply `IsDensity.integral_dz_eq`/`_dzbar_eq` to the following G; the weights available are ρ₀² on H₀₀, ρ₁² on H₁₁, ρ₀ρ₁ on H₀₁.
"Compact" means that G = 0 for ζ₂ outside a compact subset of D, so only the power of ρ₀ matters.
* (1,1), first step: G = ∂̄₁M₀φ = M₀∂̄₁φ (compact): ∂₁G, G/ρ₁ ≲ ρ₀³ against H₀₀; ∂₀G, G/ρ₀ ≲ ρ₀² against H₁₀. Second step:
  G = ∂₀M₀φ (compact): ∂̄₁G, G/ρ₁ ≲ ρ₀² against H₁₀; ∂̄₀G ≲ 1, G/ρ₀ ≲ ρ₀ against H₁₁.
* (0,1), first term: G = M₀∂₀φ (compact): ∂̄₁G, G/ρ₁ ≲ ρ₀³ against H₀₀; ∂̄₀G, G/ρ₀ ≲ ρ₀² against H₀₁.
* (0,1), second term: G = `mixedG φ`: ∂₀G, G/ρ₀ ≲ ρ₀ρ₁³ against H₁₁; ∂₁G, G/ρ₁ ≲ ρ₀²ρ₁² against H₀₁.
* (0,1), sum: Θ₀₁(φ - T₀∂₀φ) + Θ₀₁(T₀∂₀φ - T₀T̄₁∂₀∂̄₁φ) + Θ₀₁(T₀T̄₁∂₀∂̄₁φ) = Θ₀₁(φ).

## NOTEBOOK candidates
* The remark of p. 111 "t(ζ,z) = 0 when |ζ| = 1", used for Stokes' theorem, is replaced by |t| ≤ Cρ² and extended closedness, so no
  regularity of Θ up to the boundary is needed.

## Requests
* README §2: (O4) needs no maximum principle, and (O2) no C¹/C² norm; the text there can be updated.
* D: the statements of M05 in `Stub/D.lean` agree with the ones here, except `exists_norm_dz_opFst_kerM_le`, which follows from
  `exists_opFst_kerM_bounds` (second component, with ρ² ≤ ρ).
* `Stub/D.lean` also has a copy of `mem_bidisc`; the one here is in `TestOperators/Basic.lean`.
