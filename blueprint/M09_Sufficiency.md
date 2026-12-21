# M09 Sufficiency

Files: `ZeroSetsBidisk/Sufficiency.lean` (pinned `sufficiency`) and `ZeroSetsBidisk/Sufficiency/`
`Mass`, `LpBound`, `Decay`, `Pairing`, `Verification`. Paper: §2.3, pp. 110–116.

Depends on: M01, M02 (`lintegral_bKer_rpow_le`), M03 (`lintegral_potential_rpow_le`,
`lintegral_cubePotential_rpow_le`), M04, M05, M06, M07. Provides: `sol`, `exists_lintegral_sol_rpow_le`,
`coeff_eq_integral_sol`, `sufficiency`, and for M10 `lintegral_sliceMass_lt_top_iff`, `measurable_sliceMass`.

**Status: every proof of the module is written in Lean.** The only `sorry`s are the interface statements of
M01–M07 in `ZeroSetsBidisk/Stub/D.lean`. See "Integration" for a trial with the real modules A, B, C.

## 0. Route: verdict and differences

README §2 is correct; no repair is needed. Points where the written proof is simpler than the README:

1. *Weaker rates suffice.* For `M` the rate ρ² (not ρ³) and for `∂₀M` the rate ρ (not ρ²). The rate ρ² for
   `M` follows from M03 with `p = 1` and `μ = δ_ζ`, so no estimate of the logarithm is needed here. From M05
   we use only (O1), (O3), (O4) and one derivative bound, `|∂₀M₀φ| ≤ C ρ₀` for test functions `φ`.
2. *One growth condition.* In `∂_lθ_jk = ∂_jθ_lk` applied to `G`, both boundary conditions
   (`G/ρ_l ∈ L¹(|H_jk|σ)`, `G/ρ_j ∈ L¹(|H_lk|σ)`) follow from `|G| ≤ C ρ_jρ_kρ_l`.
3. *No commutation* `H₀M₁ = M₁H₀`: all identities are applied to `F = M₁ψ, T₁ψ, T̄₁ψ` (compact support in `ζ₁`).
4. `G = T₀M₁ψ`, `ψ = ∂₀∂̄₁φ`, instead of `T₀∂₀M₁∂̄₁φ` (equal by (O1)).

Difference from the paper: no smoothness of Θ up to the boundary, no regularization, no weak limit (the paper's
last step, "there is a subsequence such that `u_n → u`", needs `p > 1`); so `p = 1` is included.

## 1. The solution (`LpBound`)

    A(z) = ∫ m(ζ,z₁) dκ₁^{z₂}(ζ)                          solA
    B(z) = ∫_{w∈D} h(w,z₁) (∫ m(ζ,z₂) dκ₂^w(ζ)) dm(w)     solB
    C(z) = ∫ t(ζ₁,z₁) conj t(ζ₂,z₂) H₀₁(ζ) dσ(ζ)          solC
    u = A + B + 2 Re C                                     sol

`u` is real by definition. All integrals are Bochner integrals, equal to `0` where they do not converge; §2 shows
that they converge absolutely a.e. Measurability: `stronglyMeasurable_solA/B/C`, by
`StronglyMeasurable.integral_kernel_prod_right'` and `.integral_prod_right'`; it needs that slice kernels are
`s`-finite (`IsSliceKernel.isSFiniteKernel`, M01) and σ is σ-finite (`IsDensity.sigmaFinite`, M06).

## 2. The Lᵖ bound (`LpBound`)

* `lintegral_slicePotential_rpow_le`: if `∫_D (∫k(ζ,z)dμ)ᵖ dz ≤ C∫_D μ(D_z)ᵖ dz` for all `μ`, apply it to `μ = κ_w`
  and integrate in `w`.
* `lintegral_bKer_slicePotential_rpow_le`: for fixed `z` apply (K4) to `g(w) = ∫k(ζ,z)dκ_w(ζ)`; exchange `z` and `w`
  (Tonelli); then the previous lemma. Constant `B·C`.
* Majorants: `|A| ≤ majA = ∫|m|dκ₁^{z₂}`; `|B| ≤ 7 majB`, `majB = ∫_D b(w,z₁)∫|m(ζ,z₂)|dκ₂^w dm(w)`;
  `|C| ≤ 9 majC`, `majC = ∫_D b(w,z₂)∫c(ζ,z₁)dκ₁^w dm(w) + ∫_D b(w,z₁)∫c(ζ,z₂)dκ₂^w dm(w)`, `c = ρ(ζ)³/|1-ζ̄z|³`.
* Mixed term (`IsDensity.two_mul_norm_le`, `exists_enorm_tKer_mul_le`): from `|H₀₁|² ≤ H₀₀H₁₁`,
  `2ρ₀ρ₁|H₀₁| ≤ ρ₀²H₀₀ + ρ₁²H₁₁` (AM–GM). With `|t| ≤ 3ρ²/|1-ζ̄z|³`,
  `|t t̄ H₀₁| ≤ 9 (ρ₀/d₀³)(ρ₁/d₁³)·ρ₀ρ₁|H₀₁| ≤ 9 [b(ζ₂,z₂)c(ζ₁,z₁)H₀₀ + b(ζ₁,z₁)c(ζ₂,z₂)H₁₁]`, `d_i = |1-ζ̄_iz_i|`.
  Integrate against σ and use `IsSlicing.lintegral_left/right` (M07).
* `lintegral_majA/B/C_rpow_le`, then `exists_lintegral_sol_rpow_le` by `(a+b)ᵖ ≤ 2ᵖ(aᵖ+bᵖ)` twice.
  The constant depends on `p, ε` only.
* `lintegral_kernel_pdisc_rpow_le_sliceMass`: each slice term is at most `∫ fᵖ`.

## 3. The weighted Blaschke condition (`Mass`, `Pairing`)

* `lintegral_measure_pdisc`: `∫_D μ(D_z)dm(z) = ∫|D_ζ|dμ(ζ)` (Tonelli and `ζ∈D_z ⇔ z∈D_ζ`).
* `lintegral_sliceMass_lt_top_iff`: `∫_{D²} f < ∞ ⇔ ∫_D∫ρ²dκ₁^w dm + ∫_D∫ρ²dκ₂^w dm < ∞`, because `|D_ζ| ≃ ρ(ζ)²`.
* `lintegral_lt_top_of_rpow`: `f ∈ Lᵖ ⇒ f ∈ L¹` on `D²`, by `x ≤ 1 + xᵖ`.
* `hasMass_of_lt_top`: hence `HasMass σ H`: `∫ρ_jρ_k|H_jk|dσ < ∞` for all `j, k` (diagonal: M07; off the diagonal:
  `two_mul_norm_le`).
* `integrable_mul_of_decay`: if `|F| ≤ Cρ_jρ_k` on `D²` then `F H_jk ∈ L¹(σ)`.

## 4. Decay (`Decay`)

`Decay a b F`: `|F| ≤ Cρ₀^aρ₁^b` on `D²`. A test function has it for all `a, b` (`decay_testFunction`: minimum of
`ρ₀^aρ₁^b` on the compact support). `KernelDecay k a`: `∫_K|k(ζ,w)|dm(w) ≤ C_Kρ(ζ)^a` for all compact `K ⊆ D`.

| kernel | a | proof |
|---|---|---|
| `h`, `t`, `t̄` | 1, 2, 2 | pointwise bounds of M04 and `|1-ζ̄w| ≥ 1-r` for `|w| ≤ r` (`KernelDecay.of_norm_le`) |
| `m` | 2 | `lintegral_potential_rpow_le` with `p=1`, `μ=δ_ζ`, then `|D_ζ| ≤ Cρ²` (`kernelDecay_kerM`) |

`Decay.opFst`: `KernelDecay k a`, `F` with compact support in `ζ₁`, `Decay 0 b F` ⇒ `Decay a b (k₀F)`; `Decay.opSnd` by
the swap. So, for test functions `φ` and any `a, b`: `M₀φ:(2,b)`, `H₀φ:(1,b)`, `T₀φ:(2,b)`, `M₁φ:(a,2)`,
`H₀M₁φ:(1,2)`, `T₀M₁φ, T₀T̄₁φ, T̄₀T₁φ:(2,2)`, and `∂₀M₀φ:(1,b)` (`decay_dz_opFst_kerM`: M05's bound for `ζ₂` in the
compact support; elsewhere the function vanishes near `ζ`).

## 5. Fubini (`Pairing`)

Let `ψ` be a test function, with support in `K₀×K₁`. Each exchange is justified by absolute integrability:

| exchange | absolute integral bounded by |
|---|---|
| `∫Aψ dz = θ₀₀(M₀ψ)` (`integral_solA_mul`) | `C∫_D∫ρ(ζ)²dκ₁^w dm(w) < ∞` (`integrable_solA`, on `D×(D×D)`) |
| `∫Bψ dz = θ₁₁(H₀M₁ψ)` (`integral_solB_mul`) | `C∫ρ₀ρ₁²H₁₁dσ ≤ C∫ρ₁²H₁₁dσ` |
| `∫Cψ dz = θ₀₁(T₀T̄₁ψ)` (`integral_solC_mul`) | `C∫ρ₀²ρ₁²|H₀₁|dσ ≤ C∫ρ₀ρ₁|H₀₁|dσ` |
| `∫∫k₁k₂ψ = k₁(k₂ψ)`, `ζ∈D²` fixed (`integral_tensor_eq`) | `Cρ₀^aρ₁^b` (`lintegral_tensor_le`) |

* `integral_mul_eq_of_lintegral_lt_top` is the general statement used for `B` and `C`; it also gives `Uψ ∈ L¹` and that
  the inner integral converges absolutely for a.e. `z` with `ψ(z) ≠ 0`. This is what identifies the iterated
  integral `B` with an integral over `dm ⊗ κ₂` (`Measure.integral_compProd`).
* `map_swap_compProd_left`, `compProd_right`: `dm ⊗ κ₁` (swapped) `= |H₀₀|σ`, `dm ⊗ κ₂ = |H₁₁|σ` (M07 on indicators).
* `∫ C̄ψ = conj ∫Cψ̄ = θ₁₀(T̄₀T₁ψ)`, since `H₁₀ = conj H₀₁`; and `2Re C = C + C̄`.

Sum (`integral_sol_mul`): `∫uψ = fourSum ψ := θ₀₀(M₀ψ)+θ₁₁(H₀M₁ψ)+θ₀₁(T₀T̄₁ψ)+θ₁₀(T̄₀T₁ψ)`.

## 6. Verification (`Verification`)

Closedness, `integral_dz_eq_of_decay` (and `dzbar`): `∫∂_lG H_jk = ∫∂_jG H_lk` if `G` is smooth on `D²`,
`|∂_lG| ≤ Cρ_jρ_k`, `|∂_jG| ≤ Cρ_lρ_k`, `|G| ≤ Cρ_jρ_kρ_l`. (`wexp i j k` is the exponent of `ρ_i` in `ρ_jρ_k`; the
conditions on exponents are closed by `decide`.) The three uses with derivatives in both variables:

| use | (j,k,l) | G | `∂_l` or `∂̄_l` of G | other derivative | needed |
|---|---|---|---|---|---|
| (1,1) first, ∂ | (0,0,1) | `M₀∂̄₁φ` (2,b) | `M₀∂₁∂̄₁φ` (2,b) | `∂₀M₀∂̄₁φ` (1,b) | (2,1); (2,0); (1,1) |
| (1,1) second, ∂̄ | (1,0,1) | `∂₀M₀φ` (1,b) | `∂₀M₀∂̄₁φ` (1,b) | `φ-H₀φ` (1,b) | (1,2); (1,1); (0,2) |
| (0,1) first, ∂̄ | (0,0,1) | `M₀∂₀φ` (2,b) | `M₀∂̄₁∂₀φ` (2,b) | `φ-T₀∂₀φ` (2,b) | (2,1); (2,0); (1,1) |
| (0,1) second, ∂ | (1,1,0) | `T₀M₁ψ` (2,2) | `H₀M₁ψ` (1,2) | `T₀∂₀φ-T₀T̄₁ψ` (2,2) | (1,2); (0,2); (1,1) |

* **(0,0)** `fourSum_zero_zero`, `ψ=∂₀∂̄₀φ`: `M₀ψ=φ`; `H₀M₁ψ=H₀∂₀∂̄₀(M₁φ)=0`; `T₀T̄₁ψ=T₀∂̄₀(T̄₁∂₀φ)=0`;
  `T̄₀T₁ψ=T̄₀∂₀(T₁∂̄₀φ)=0`. Closedness is not used.
* **(1,1)** `fourSum_one_one`, `ψ=∂₁∂̄₁φ`: `θ₀₀(M₀ψ)=θ₀₀(∂₁M₀∂̄₁φ)=θ₁₀(∂₀M₀∂̄₁φ)=θ₁₀(∂̄₁∂₀M₀φ)=θ₁₁(∂̄₀∂₀M₀φ)=θ₁₁(φ-H₀φ)`;
  `H₀M₁ψ=H₀φ`; `T̄₁∂₁=0`, `T₁∂̄₁=0`.
* **(0,1)** `fourSum_zero_one`, `ψ=∂₀∂̄₁φ`: `θ₀₀(M₀ψ)=θ₀₀(∂̄₁M₀∂₀φ)=θ₀₁(∂̄₀M₀∂₀φ)=θ₀₁(φ-T₀∂₀φ)`.
  With `G=T₀M₁ψ`: `∂₀G=H₀M₁ψ`, because `M₁ψ=∂₀(M₁∂̄₁φ)` and `H₀∂₀F=∂₀T₀∂₀F`; and
  `∂₁G=T₀∂₁M₁∂̄₁(∂₀φ)=T₀∂₀φ-T₀T̄₁ψ`. So `θ₁₁(H₀M₁ψ)=θ₀₁(T₀∂₀φ-T₀T̄₁ψ)`. The third term is `θ₀₁(T₀T̄₁ψ)` and the
  fourth is `T̄₀∂₀(…)=0`. Sum `θ₀₁(φ)`; the integrals are split by `integrable_mul_of_decay`.
* **(1,0)**: `θ₁₀(φ)=conj θ₀₁(φ̄)` (`coeff_one_zero_eq`), `∂₀∂̄₁φ̄ = conj(∂₁∂̄₀φ)`, and `u` is real.

`coeff_eq_integral_sol` collects the four cases. `sufficiency`: choose `(σ,H)` by `exists_density`; §3 gives `HasMass`;
§6 the equation; §2 the bound with constant `C^{1/p}`; local integrability since `u ∈ Lᵖ ⊆ L¹(D²)`.

## 7. NOTEBOOK candidates (paper)

* p. 116, the display after "integrating first in `z₁`": `∫_{ζ₁∈D} θ₁₁(D_{ζ₁},z₂)^{p-1}(1-|ζ₁|²)²θ₁₁(ζ₁,z₂)dm(ζ₁)` lacks the integration in `z₂`.
* p. 115: `(1-|ζ₂|)^{2p-2}` and `(1-|z₂|)^{2p}` should be `(1-|ζ₂|²)^{2p-2}`, `(1-|z₂|²)^{2p}`; in the last line of (15),
  `(1-|z₁|²)^{2p-2}` should be `(1-|ζ₁|²)^{2p-2}`; `D²_ζ` should be `D_ζ`.
* p. 116, last step: `Θⁿ → Θ` with `Θⁿ` smooth on the closed bidisc and controlled norms is only quoted, and a weakly
  convergent subsequence `u_n → u` needs `p > 1`. Not needed here.
* p. 111: the Stokes argument is applied to a form with a logarithmic pole at `ζ₂ = z₂` and coefficients unbounded in
  `z₂`; the paper does not remove a small disc. Not needed here.
* Gap or simplification: with the weight `1-|ζ|²` in the projections the kernels give all `1 ≤ p < ∞`.

## 8. Requests and integration

Used from other modules, with the names of the drafts in `../bp-A`, `../bp-B`, `../bp-C`: exactly the list in `Stub/D.lean`.
One statement there does not exist elsewhere: `exists_norm_dz_opFst_kerM_le`. It follows in ten lines from B's
`exists_hasDecay` (field `dz_opFst_kerM`), and must go in `Sufficiency/Decay.lean` at integration.

**Trial integration** (21 December, working copies of A, B, C, none of them final): `Stub/D.lean` replaced by the real
modules. Everything compiled, and `#print axioms` for `sufficiency`, `necessity`, `theorem21`, `theorem24` gave only
`propext`, `Classical.choice`, `Quot.sound`. It is in `scratch/int` of worktree bp-D (not committed); the edits are
those of `scratch/int/integ.py`:

1. `Kernels.lean` imports `Operators` and loses its copies of `mem_disc`, `isOpen_disc`, `rho_pos`, `rho_le_one`,
   `rho_le_two_mul`, `measurable_rho`, `measurable_bKer` (also in A).
2. `Potentials.lean` imports `Kernels` in place of `Stub.A`.
3. `Sufficiency/Mass.lean` imports `Potentials`, `TestOperators.Decay`, `Slices` in place of `Stub.D` and loses
   `measurable_mKer`, `measurable_hKer`, `measurable_tKer` (also in B).
4. `Sufficiency/Decay.lean` receives `exists_norm_dz_opFst_kerM_le`.
5. `MainTheorem.lean` imports `Necessity`.

## 9. Implementation notes

* In this Mathlib the extended norm is `eNorm` (`enorm` is deprecated), `eLpNorm f p μ = ∞` when `f` is not a.e. strongly
  measurable, and `MemLp` is reached by `memLp_iff_eLpNorm_of_ne_zero`.
* `∫⁻ ζ, ∫⁻ z in S, f ∂μ` attaches `∂μ` to the inner integral, and `∫⁻ z, f + ∫⁻ …` takes the whole sum as integrand:
  write parentheses.
* `measurable_tKer.comp (…)` against a goal `Measurable fun x ↦ tKer (f x) (g x)` times out; use `measurable_tKer_comp`.
