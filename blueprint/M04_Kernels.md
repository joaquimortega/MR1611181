# M04 Kernels (`ZeroSetsBidisk/Kernels.lean`)

Depends on: `KernelDefs`, five elementary facts of M01 (see Requests). Provides: (K1)-(K3) for `mKer`, `qKer`, `hKer`,
`tKer`; the complex kernels `kerM`, `kerH`, `kerTbar`; the one-variable calculus `HasWirtAt`.
**Status: every declaration is proved (no `sorry`).** What follows documents the proofs.

## Overview
Write u = `uKer ζ w` = 1/(1-ζ̄w), ρ = `rho ζ` = 1-ζζ̄, so ζ̄wu = u-1 (`conj_mul_uKer`). Everything is a rational function of
ζ, ζ̄, w, w̄ except log|ζ-w|² and log|1-ζ̄w|². All derivatives are obtained by the calculus rules of `HasWirtAt` and
checked by `field_simp; ring` after the substitution `ofReal_rho : ρ = 1 - ζ ζ̄`.

Difference from the paper: the paper has the unweighted kernels (3) (weight ρ⁰) and cites Andersson for (9); here the weight is ρ¹
and the identities and bounds are proved.

## 1. Calculus
`dz₁ f`, `dzbar₁ f`: ∂f, ∂̄f in one variable. `HasWirtAt f a b z` : `f` has real derivative v ↦ a v + b v̄ at z, i.e. ∂f = a,
∂̄f = b (`dz_eq`, `dzbar_eq`, `of_differentiableAt`). Rules: `const`, `of_hasDerivAt` (holomorphic: b = 0), `conj_id`,
`star` (conjugate: (b̄, ā)), `add`, `sub`, `mul`, `const_mul`, `pow`, `inv`, `comp` (with a holomorphic function), `log_normSq`:
∂ log|f|² = a/f + conj(b/f). `self_left`, `self_right` replace a (or b) by `dz₁ f z` (`dzbar₁ f z`); useful after an `∃ a`.

## 2. Decomposition
m = L + S off the diagonal (`kerM_eq_add`), with L = `kerL` = (1/π) log|ζ-w|² and
π S = -log|1-ζ̄w|² + ρ(u+ū-1) + ½ρ²(u²+ū²-1) (`kerS`), which is smooth on D×D (`contDiffOn_kerS`).
t = -(ρ²/π) w (u+u²+u³) (`tKer_eq`, since 3-3a+a² = 1+(1-a)+(1-a)²), h = q + q̄ + 2ρ/π (`kerH_eq`).

## 3. Derivatives
| Lemma | Content |
|---|---|
| `hasWirtAt_rho` | ∂ρ = -ζ̄, ∂̄ρ = -ζ |
| `hasWirtAt_uKer_fst`, `_snd` | ∂̄_ζ u = w u², ∂_w u = ζ̄ u², the other two are 0 |
| `hasWirtAt_kerS_fst` | π ∂_ζ S = π `dzS` = ρ² w̄(ū+ū²+ū³) - ζ̄u - ρζ̄u²; ∂̄_ζ S is the conjugate |
| `hasWirtAt_dzS` | ∂̄_ζ ∂_ζ S = -h |
| `hasWirtAt_kerS_snd` | π ∂_w S = π `dwS` = ζ̄(u+ρu²+ρ²u³) |
| `hasWirtAt_dwS_snd` | ∂̄_w ∂_w S = 0 (S(ζ,·) harmonic) |
| `hasWirtAt_dwS_fst` | ∂̄_ζ ∂_w S = 3ρ²u⁴/π |
| `hasWirtAt_tKer_fst` | ∂_ζ t = q, and the value of ∂̄_ζ t |
| `hasWirtAt_tKer_snd` | ∂_w t = -3ρ²u⁴/π, ∂̄_w t = 0 |
| `hasWirtAt_qKer_snd` | ∂̄_w q = 0 |
| `dzS_add_inv` | ∂_ζ m = `dzS` + 1/(π(ζ-w)) = (ρ²/π) u²/(ζ-w) - t̄ |

The identity ∂̄_ζ∂_w S = -∂_w t gives (O4) without the maximum principle of the README. The last line shows that ∂_ζ m
is O(ρ²): from 1/(ζ-w) - ζ̄u = ρu/(ζ-w), used twice, and w̄ū + w̄ū² - ζ̄(ū²-1) = ρw̄(ū+ū²).

## 4. Bounds (K3)
Elementary: ρ(ζ), ρ(w) ≤ 2|1-ζ̄w| ≤ 4, so |u| ≥ ½; |1-ζ̄w|² - |ζ-w|² = ρ(ζ)ρ(w) (`sq_norm_sub_sq_norm`, M01).
* `abs_hKer_le` (7), `norm_tKer_le` (3): 1 ≤ 8|u|³, |u| ≤ 4|u|³, |u|² ≤ 2|u|³ and π > 3.
* `mKer_eq`: with d = |1-ζ̄z|, x = ρ(ζ)ρ(z)/d² = 1-|φ|²,
  π m = [log(1-x)+x+x²/2] + ρ³|z|²(2d²+2ρ(z)+|z|²ρ)/(2d⁴). It also holds for ζ = z with `Real.log 0 = 0`.
  Proof: real coordinates, ζ̄z = X+iY, `mKer_aux`: X is eliminated by 2(1-X) = d²+1-|ζ|²|z|², Y² by Y² = d²-(1-X)².
* `abs_log_one_sub_add_le`: |log(1-x)+x+x²/2| = Σ_{n≥0} x^{n+3}/(n+3) ≤ x³(1 + Σ_{n≥1} xⁿ/n) = x³(1-log(1-x)).
* `abs_mKer_le`: |m| ≤ 5 (ρ³/d³)(1 + log(d²/|ζ-z|²)), for all ζ, z ∈ D (on the diagonal the logarithm is 0 in Lean). Proof:
  x³ ≤ 8ρ³/d³, second term ≤ 5ρ³/d³, 13 ≤ 5π; the diagonal is treated separately.
* `exists_norm_uKer_le`: for K ⊂ D compact, |u(ζ,w)| ≤ B on D×K, B ≥ 1.

## 5. Smoothness, measurability
`contDiffOn_{uKer,kerS,dzS,dwS,qKer,kerH,tKer,kerTbar}` on `disc ×ˢ disc`; `measurable_{mKer,hKer,tKer}` (uncurried).

## NOTEBOOK candidates
* p. 106, display after (2): the factor of Π should be 1/π² if dm is Lebesgue measure of ℂ² (test u = 1: ∫_{D²} π(ζ,z) dm(ζ) = π²).
* p. 107 (3): the bracket of m is right, but the factor i is missing (NOTEBOOK N-02). p. 111 (9): no mistake. ∂∂̄_ζ and ∂∂̄_z of the
  printed bracket of m were checked numerically (πδ - (2Re(1-ζ̄z)⁻² - 1) and πδ up to the normalization); (9) follows from §4.
* Simplification: in (9), log(1-x)+x = O(x²(1+log 1/(1-x))) and ρ ≤ 2|1-ζ̄z| give the bound of m in two lines.

## Requests
* M01 (A): `mem_disc`, `isOpen_disc`, `rho_pos`, `rho_le_one`, `rho_le_two_mul` are in both files with the same statements. At
  integration delete the first section of `Kernels.lean` ("Facts of M01") and import `ZeroSetsBidisk.Disc`.
* M09 (D): `Sufficiency/Mass.lean` redeclares `measurable_mKer`, `measurable_hKer`, `measurable_tKer`; delete them there.
