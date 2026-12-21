# Formalization notebook

**Source.** J. Ortega-Cerdà, *Zero sets of holomorphic functions in the bidisk*, Ark. Mat. **36** (1998), 103–117 (MR1611181).
The print is authoritative; PDF page N is journal page 102 + N. The TeX preprint has the same formulas, so every entry about a
formula applies to both.

**Verdict.** Theorems 2.1 and 2.4, Proposition 2.2, Corollary 2.3 and Lemmas 2.6 (after correcting a misprint; the measure space must be σ-finite, N-36) and 2.7 are right as intended.
Lemma 2.8 needs `1 < p`, which is the standing assumption of its section. Formula (4) = (8) has two wrong signs and `m` in (3) lacks a factor `i`;
this does not affect the proof, which uses only absolute values of the kernels and the value of `L` at the origin. The remaining
entries are misprints, or steps that the paper leaves to the reader and that can be filled in. The formalization is complete (§2); the
corrected version of the paper is `fixed/zero_sets_bidisk_fixed.pdf`. The entries were audited independently (`reviews/rv2_analysis_notebook.md`).

**Classes.** E: false as printed. T: misprint or lost constant, harmless. G: step or hypothesis missing. C: clarification.
S: simplification. D (second section): divergence of the formalization.
**Confidence.** "high": proved by hand and, where numbers are given, checked numerically. Scripts (local, not in git):
`fixed/audit/formula4.py`, `extra.py`, `ineq.py`.

**Conventions.** `a = ζ̄z`, `ρ = 1-|ζ|²`, `x = (1-|ζ|²)(1-|z|²)/|1-ζ̄z|²`, so `|ζ-z|²/|1-ζ̄z|² = 1-x`; `dζ∧dζ̄ = -2i dm`; `∂∂̄u = ∑ u_jk dz_j∧dz̄_k`,
`θ_jk = u_jk`.

## 1. Entries on the paper

### Formulas for the solution operator (pp. 106–107, 110)

**N-01 (T) p. 106, projection.** Printed: `Π[u](z) = (1/π) ∫_{D²} π(ζ,z) u dm`. Correct: `1/π²`.
*Why*: `π(ζ,0) = 1` and `Π[1] = 1`, while `D²` has area `π²`. High.

**N-02 (E) p. 107, (3), kernel `m`.** Printed: `m = (1/2π)[…]`. Correct: `m = (i/2π)[…]`; the bracket is right.
*Why*: with `∂∂̄u` as argument, as in Theorem 2.5, the term `M₁I₂` must give `(1/π)∫[…] u₁₁ dm`, and
`(i/2π)(i/2)(-2i)² = 1/π`. Reading the argument as `Θ = i∂∂̄u` does not help: it repairs the terms with `m` and spoils
those with `t` and `k`. *Check*: `u = |z₁|²`, `z₁ = 0.4+0.3i`: `u - Πu = -0.25`; with the printed `m`, `L[∂∂̄u] = +0.25i`; with the factor `i`, `-0.25`. High.

**N-03 (E) pp. 107 and 110, (4) and (8): two signs.** Printed: `… - T̄₁T₂ + M₁I₂ - M₁P̄₂ + T₁K̄₂`. Correct, with the paper's definition
`A₁B₂[Θ] = ∫ a₁∧b₂∧Θ`:

  `L = Π⁰₁M₂ + M₁Π⁰₂ + T̄₁K₂ + K̄₁T₂ + T̄₁T₂ + M₁I₂ - M₁P̄₂ - T₁K̄₂`,

and the same in (8) (`+ t̄₁∧t₂`, `- t₁∧k̄₂`; equivalently `+ k̄₂∧t₁`).
*Why*: in one variable let `P`, `Q`, `0` be the projections onto holomorphic, antiholomorphic and constant functions. Then
`(1/π)∫ (z ρ/(1-a) + z ρ/(1-a)²) ∂u dm = (P-0)u` and `(1/π)∫ ρ/((1-a)(ζ-z)) ∂̄u dm = -(1-P)u`. The *scalar* identity
`1-PP-QQ+00 = 0M+M0+(P-0)(1-P)+(1-Q)(Q-0)-(P-0)(Q-0)+M·1-MQ+(Q-0)(1-Q)`, `M = 1-P-Q+0`, has the printed signs. But
`dζ̄₁∧dζ₂∧dζ₁∧dζ̄₂ = -4 dm` and `dζ₁∧dζ̄₂∧dζ₂∧dζ̄₁ = +4 dm`, so as wedge products `T̄₁K₂` and `K̄₁T₂` equal the scalar products, and
`T̄₁T₂`, `T₁K̄₂` equal *minus* the scalar products.
*Check*: on the 81 monomials `z₁^a z̄₁^b z₂^c z̄₂^d`, `0 ≤ a,b,c,d ≤ 2`, at a point of `D²`, `u = Πu + L[∂∂̄u]` holds with error `< 10⁻¹⁴`
for the corrected form (with N-01, N-02); the printed form has error of order 0.6. For the real function `u = 2Re z₁z̄₂` at
`z = (0.4+0.3i, -0.25+0.55i)`, `u - Πu = 0.13` and the printed `L[∂∂̄u] = 0.13 - 1.18i` is not even real. Of the 256 choices of signs only two are right, the one above and
`(+,-,+,-,-,+,+,-)`; without the factor `i` of N-02 none is. *Consequences*: none. In (6) all the terms with `T` vanish, and §2.3 uses
only absolute values. High.
*Probable origin of the slip*: (4) is correct if `A₁B₂` is read as the product of the scalar operators acting on the coefficients, and wrong with
the definition by wedge products printed on p. 106.

**N-04 (S) p. 107, (4).** Since `(1-Q-P+0) = M`, one has `M₁Π⁰₂ + K̄₁T₂ + T̄₁T₂ - M₁P̄₂ = 0` on closed currents, and (4) reduces to four terms,
symmetric under conjugation: `L = Π⁰₁M₂ + M₁I₂ + T̄₁K₂ - T₁K̄₂`. Same check, error `10⁻¹⁵`. High.

**N-05 (C) pp. 106–107, argument of `L`.** `L` is applied to `∂∂̄u` in (2) and Theorem 2.5, but `L[Θ]` is called the solution of `i∂∂̄v = Θ`.
With the kernels of N-02 and N-03 the solution is `L[-iΘ]`. High.

**N-06 (C) pp. 106–107, meaning of (2) in `Lᵖ`.** For general `u ∈ Lᵖ` the integral defining `L[∂∂̄u]` need not converge absolutely, so
"we can extend the decomposition to all `Lᵖ`" defines `L[∂∂̄u]` as `u - Πu`. Likewise "`L[Θ] ∈ Lᵖ` is necessary and sufficient" presupposes a
meaning for `L[Θ]`. Harmless: the paper uses (2) only for `u` smooth up to the boundary. High. For `u` plurisubharmonic in `Lᵖ`, `1 < p`, which is the case stated before (2), §§2.2–2.3 give
(11)–(13) `∈ Lᵖ`, so the integral converges absolutely a.e.; the objection concerns a general `u ∈ Lᵖ`, where `∂∂̄u` is only a distribution.

### Statements (pp. 103–105)

**N-07 (C) pp. 103–105, range of `p`.** The abstract says `1 < p < ∞`, Theorem 2.1 `1 ≤ p < ∞`. The proof is for `1 < p` (p. 105); `p = 1`
is Theorem 2.4, quoted from [C], [A], through the Fubini remark on p. 105 (correct, because `|ζ-z|/|1-ζ̄z|` is symmetric and
`|D_z| = πε²(1-|z|²)²/(1-ε²|z|²)²`). The paper's own argument does not cover `p = 1`: the projection `Π` and the kernel
`1/|1-ζ̄z|²` are not bounded on `L¹` (N-22). Corollary 2.3 and Proposition 2.2 do not state a range; both hold for `1 ≤ p < ∞`. High.
At `p = 1` the obstacle is only the unweighted kernels: the limit step of p. 116 does not need weak compactness (N-31), and weighted kernels give
`p = 1` as well (D-03, D-05).

**N-08 (T) p. 104.** Printed: `θ₁₁ = Δ_{z₁}u`. With `Θ = i∑θ_ij dz_i∧dz̄_j = i∂∂̄u` one has `θ₁₁ = ∂₁∂̄₁u = ¼Δ_{z₁}u`. Harmless constant. High.

**N-09 (G) p. 104, slices.** Printed: "`θ₁₁(z₁,z₂)` is a positive measure in the first variable, if we fix `z₂`". This holds for almost every `z₂` only:
`u(·,z₂)` is subharmonic or `≡ -∞`, and the second case does occur (`u = log|z₂|`, `z₂ = 0`). The slices, defined for a.e. `z₂`, disintegrate the
measure `θ₁₁` with respect to `dm(z₂)`, and this is all that (1) needs. High.

**N-10 (C) p. 105, Corollary 2.3.** (a) `V` must be taken with multiplicities (a divisor), or `f` be allowed any multiplicities. (b) `n_V(z) = ∞` when a disc of
the cross lies in `V`, which happens for a null set of `z`. (c) If `V` is the divisor of `f`, the slices of `i∂∂̄log|f|` are
`(π/2)∑δ_a`, so (1) is `(π/2)n_V` a.e. (d) The proof also needs that `V` is the divisor of some
`h ∈ H(D²)` (Cousin II on `D²`), and that a solution `u` of `i∂∂̄u = i∂∂̄log|h|` equals `log|h| + Re g`, `g` holomorphic, so that `f = he^g`. High.

**N-11 (G) p. 105, Remark on `Dⁿ`, `n > 2`.** "The same proof can be carried out" is not justified as written: formula (4) and the Stokes step on
p. 111 are specific to two variables, and the paper gives no argument for `n > 2`. The condition of the Remark is nevertheless right according to a
**sketch** by the weighted method (rv2, "N-11"), **not formalized**: necessity is the local argument of D-04, one variable at a time; for sufficiency,
`v - H₁⋯H_n v = Σ H₁⋯H_{i-1}M_i∂_i∂̄_i v`, and `H₁⋯H_n v` is a pluriharmonic function plus terms `T_jT̄_k(…)θ_jk`, `j ≠ k`, bounded as for `n = 2`;
a general `Θ` is treated by dilation, regularization and an `L¹_loc` limit. Only the identity was checked numerically (`n = 3`); the rest is a hand
sketch. It is *not* established that the paper's own formula and Stokes step extend. The corrected paper keeps the claim and drops "the same proof".

### Necessity (pp. 107–110)

**N-12 (T) p. 108, (5).** The factor `1/π²` before the first integral is missing (it is absent also in the next display and in `R`). Harmless. High.

**N-13 (T) p. 108, change of variables.** Printed: `∫ π(ζ,0)u_z(ζ) = ∫ u_z(τ_z(ζ)) dm(ζ)`. Correct: `∫ π(ζ,0)u_z(ζ) dm(ζ) = ∫ u(τ_z(ζ)) dm(ζ)`.
The Jacobian in the next line is right. High.

**N-14 (T) p. 108, Lemma 2.6.** Second hypothesis, printed: `∫ K(x,y)h(x)^p dμ(y) ≤ Ch(y)^p`. Correct: `dμ(x)`. With `dμ(y)` the left side would depend on `x`. High. For the measure space see N-36.

**N-15 (C) p. 108, choice of `β`.** For `R` the two conditions are `βq > -1` and `βp > -3`, with `β < 0`; for the kernels `1/|1-ζ̄z|²` used later,
`-min(1/p,1/q) < β < 0`. Such `β` exist for `1 < p < ∞`; not every `β ∈ (-1,0)` works. High.

**N-16 (T) p. 109, (6).** The common factor `i/2π` is right for the first term; the second has `i/2` from (3): `∫ (i/2) m(ζ₁,0)δ₀(ζ₂)dζ₂∧dζ̄₂∧∂∂̄u_z`. High.

**N-17 (T) p. 109, the two displays after (6).** The equalities omit constants and `dm`. The exact form of (5)+(6), with `M⁰(ζ,z) = log(1-x)+x`, is

  `u(z) = π⁻²∫ u(η) ∏ⱼ((1-|z_j|²)/|1-z̄_jη_j|²)² dm + π⁻²∫ M⁰(ζ₂,z₂)((1-|z₁|²)/|1-ζ₁z̄₁|²)² θ₂₂ + π⁻¹∫_D M⁰(ζ₁,z₁)θ₁₁(ζ₁,z₂)`.

*Check*: error `< 10⁻¹⁵` on the 81 monomials. The constants are positive, so "both terms are negative" is right. High.

**N-18 (C) p. 109, last inequality.** Correct. It is `log(1-x) + x ≤ -x²/2`, `0 ≤ x < 1`, immediate from the power series. (4·10⁶ random points, no violation.) High.

**N-19 (T) p. 110.** Printed: `Θⁿ = ∂∂̄u_n → ∂∂̄u = Θ`. Correct: `i∂∂̄u_n → i∂∂̄u`. High.

**N-20 (G) p. 110, regularization.** The `u_n` must be plurisubharmonic, not just smooth: the estimate for `u_n` rests on the positivity of `Θⁿ`. Dilate and
convolve `u` (which is a.e. equal to a plurisubharmonic function, as `Θ ≥ 0`). The limit is then justified because
`∫ψ(z)θ₁₁(D_{z₁},z₂) dm = ∫Ψ dθ₁₁` with `Ψ(ζ₁,z₂) = ∫_{D_{ζ₁}}ψ(z₁,z₂) dm(z₁)`, continuous with compact support. High.

### Sufficiency (pp. 110–116)

**N-21 (T) p. 111, the terms `T̄₁K₂` and Stokes.** (a) `t` already contains `dζ` in (3), but is written as a coefficient here; constants are omitted. (b) In the
Stokes identity the second integral has the wrong sign. With `B̄` the coefficient of `t̄`, `F = (1-|ζ₂|²)(1-ζ₂z̄₂)/((1-ζ̄₂z₂)(1-|z₂|²))` and
`ℓ = log|(1-ζ̄₂z₂)/(ζ₂-z₂)|²`,

  `0 = ∫∂₁B̄ F ℓ θ₂₂ dm - ∫B̄ ∂₂F ℓ θ₁₂ dm + ∫B̄ (1-|ζ₂|²)/((1-ζ̄₂z₂)(ζ₂-z₂)) θ₁₂ dm`

(all three with the common factor `-4i`, absorbing the wedges). *Why*: `d(B̄Fℓ)∧dζ̄₁` contains `dζ₂∧dζ̄₁ = -dζ̄₁∧dζ₂`.
*Check*: error `7·10⁻¹⁵` with these signs, 6.0 with the printed ones. (c) The boundary integral over `|ζ₂| = 1` vanishes because `F = ℓ = 0` there, which the
text does not say; the singularity at `ζ₂ = z₂` is logarithmic and gives no contribution. Only absolute values are used, so (10) is unaffected. High.

**N-22 (G) p. 113, Lemma 2.8: `1 < p`.** The statement gives no range, and it is false for `p = 1`. *Why*: for a unit mass at `(r,0)` the hypothesis has `L¹` norm bounded in
`r`, while the conclusion is at least `c∫_D dm(z₁)/|1-rz₁|² = -cπ log(1-r²)/r² → ∞` (6.4, 12.6, 19.6 for `r` = .9, .99, .999, `c = 1`); a sum of
masses `2^{-k}` at `(r_k,0)`, `log 1/(1-r_k²) = 2^k`, is a counterexample. For `1 < p` it holds; with a point mass the corresponding ratio is bounded for `p = 1.5, 2, 3`.
The standing assumption `1 < p` of p. 105 covers it. High.

**N-23 (T) p. 113 (and p. 115), sub-mean inequality.** Printed: `1/(|1-ζ₁z̄₁|²|1-ζ₂z̄₂|²) ≤ |D_ζ|⁻¹∫_{D_ζ}…` with constant 1. This is false in general: `D_ζ` is a Euclidean disc whose centre is
not `ζ`. *Check* (one variable, `z = .9999`, `ζ = .999`): the average is `0.98`, `0.57`, `0.047` times the value at `ζ` for `ε = .1, .5, .9`. Correct: `≲`, constant depending
on `ε` (`D_ζ` contains a disc centred at `ζ` of radius `≃ 1-|ζ|²`; or `|1-ζz̄| ≃ |1-ηz̄|` for `η ∈ D_ζ`). Pages 114 and 116 print `≲`. High.

**N-24 (C) p. 112, Lemma 2.7, notation.** `(1-|ζ₁|²)²θ₁₁(D_z)` means the measure `(1-|ζ₁|²)²dθ₁₁(ζ)` evaluated on `D_z = D_{z₁}×D_{z₂}`; as printed `ζ` is free. The proof is correct, as
`(1-|ζ₁|²)² ≃ |D_{z₁}|` on `D_{z₁}`, and `|θ₁₂|² ≤ θ₁₁θ₂₂`. High.

**N-25 (T) p. 114, after Fubini.** Printed: `μ(D_ζ)` in the numerator. Correct: `μ(D_ζ)^{p-1}`, as in the final bound of p. 115. High.

**N-26 (T) p. 115.** Final bound, next display and (15): (a) `(1-|ζ₂|)`, `(1-|z₂|)` should be `(1-|ζ₂|²)`, `(1-|z₂|²)` (harmless, they are comparable); (b) `D_ζ²` and bold `D_ζ` should be `D_ζ`;
(c) in the last line `(1-|z₁|²)^{2p-2}` should be `(1-|ζ₁|²)^{2p-2}`; (d) the last `=` should be `≃`. High.

**N-27 (G) pp. 114–115, radii.** For `z ∈ D_ζ` neither `D_z ⊂ D_ζ` nor `μ(D_z) ≳ μ(D_ζ)` holds with the same `ε`, so "we may assume `D_{z₂} ⊂ D_{ζ₂}`" and the `≳` in (15) are not literally
correct. One needs two radii `ε < δ < 1` with `z ∈ D_ζ(ε) ⇒ D_ζ(ε) ⊂ D_z(δ)`, and the independence of `ε` for measures on `D²`: `‖μ(D_z(δ))/|D_z(δ)|‖_p ≲ ‖μ(D_z(ε))/|D_z(ε)|‖_p`. This is the
two-variable version of Proposition 2.2 (same covering proof), used but not stated. The same applies to p. 116, "argue as in (15)", where Proposition 2.2 suffices. High.
The formalization of Lemma 2.8 (M13) avoids the two-variable version: the local part is treated with a radius `δ` small with respect to `ε`, so that the
larger radii which appear stay `≤ ε` and the hypothesis applies directly. The corrected paper does this, with `δ₁ = 2δ/(1+δ²)`,
`δ₂ = 2δ₁/(1+δ₁²) ≤ ε`, on pp. 113–116.

**N-28 (T) p. 115.** "`dμ = (1-|ζ₁|²)(1-|ζ₂|²)|θ₁₂|dm` and `dμ = (1-|ζ₂|²)²θ₂₂dm` respectively … (11) and (12)": the order is reversed; the first gives (12), the second (11). High.

**N-29 (T) p. 116, after "integrating first in `z₁`".** The integral must also run over `z₂`: `∫_{D²} θ₁₁(D_{ζ₁},z₂)^{p-1}(1-|ζ₁|²)²θ₁₁(ζ₁,z₂) dm(ζ₁)dm(z₂)`. High.

**N-30 (G) p. 116, regularization of `Θ`.** Only a reference to [C] is given for the bound on `Θⁿ`. It can be proved so: let `Θʳ` be the pull-back of `Θ` by `z ↦ rz`, `r < 1`. As `rD_{z₁}(ε) ⊂ D_{rz₁}(ε)` (Schwarz–Pick),
`θʳ₁₁(D_{z₁},z₂) ≤ θ₁₁(D_{rz₁},rz₂)`, whose `Lᵖ` norm is at most `r^{-4/p}‖θ₁₁(D_{z₁},z₂)‖_p`. A convolution at a scale small with respect to `1-r` is an average of small translates and costs a slightly larger `ε`
(Proposition 2.2). High (hand proof, sketch).

**N-31 (C) p. 116, last limit.** "There is a subsequence such that `u_n → u`" means weak convergence in `Lᵖ`, by reflexivity (`1 < p < ∞`); it fails for `p = 1`. High. The limit step itself does not need it: the `u_n` are plurisubharmonic and bounded in `L¹`, so a subsequence
converges in `L¹_loc`.

**N-32 (C) checked and correct.** The bounds (9) (numerical suprema 1.7 and 3); the two derivative estimates of p. 111 (`∂₁t̄ ∝ 1-(1-a)⁻²`, constant 3 in both); `log ≃ x` for pseudohyperbolic distance `≥ 1/2` (constants 1 and 1.85); (10) from the previous display;
the claim (11)–(13); (16) and the bound that follows; (7) and its consequence; the inequality from [R]; the Jensen steps.

### Added by the independent audit

**N-36 (C) p. 108, Lemma 2.6, "measure space".** The measure must be σ-finite (or s-finite), for Tonelli's theorem. For an arbitrary measure space
the lemma is false, even with N-14. *Example*: `M ⊂ ℝ/ℤ` a meagre Borel set of full measure; `X = A ⊔ B`, two copies of `ℝ/ℤ`, with the measure on
`A` equal to 0 on meagre sets and `∞` on the other Borel sets, and Lebesgue measure on `B`; `K(x,y) = 1` if `x ∈ A`, `y ∈ B`, `x-y ∈ M`, else 0.
With `h = 1`, `C = 1` both hypotheses hold, but `f = 1_B` has norm 1 and `Tf = 1` on `A`, so `‖Tf‖_p = ∞`. Harmless: the lemma is used for Lebesgue
measure. High (hand proof). In Lean: `[SFinite μ]`.

### References and language

**N-33 (E) p. 117, [A].** Printed: *Bull. Soc. Math. France* **109** (1985), 135–154. Proposed: *Bull. Sci. Math.* (2) **109** (1985), no. 2, 135–154
(MR0802530). *The journal is wrong: certain*: on Numdam, the archive of *Bull. Soc. Math. France*, tome 109 is 1981 and 1985 is tome 113, and neither has an
article by Andersson on pp. 135–154. *That it is Bull. Sci. Math.: high, not certain*: it rests on the reference list of C. Horowitz, Proc. Amer. Math.
Soc. **127** (1999), seen through a web search only; the MathSciNet record was not consulted. To be confirmed by the author.

**N-34 (T) p. 117, other references.** [BO] appeared: Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) **24** (1997), no. 3, 571–591 (Numdam). [C]: "fonctions *de* certaines classes" (printed "des"). [Le]: "Fonctionnelles". [S]: "les solutions *de l'opérateur*" (printed "del l'operateur"). [AČ]: "Toeplitz"
(printed "Toepliz"), editor "Marcantognini" (printed "Marcantogini"). [BO], [C], [Le] and [S] were checked on line (Numdam, CiNii): high. [AČ] was not found on line; its two spellings are
corrected from general knowledge: medium.

**N-35 (T) language.** p. 104 "it can expressed" → "it can be expressed"; p. 105 "Fixed `z`" → "For fixed `z`", "the number of points that `V` meets the cross" → "in which"; p. 107 "cancelations", "do not allow to obtain"; p. 110 "the definition … are given".

## 2. Simplifications and divergences of the formalization

All statements listed in `blueprint/README.md` §1 are proved, without `sorry`, using only the axioms `propext`, `Classical.choice`, `Quot.sound`
(statements in `ZBChallenge.lean`; reviews `reviews/rv1_statements.md`, `reviews/rv2_analysis_notebook.md`).

- **D-01 Currents (S).** A closed positive (1,1)-current is given by four linear functionals `θ_jk` on complex test functions, with positivity and
  `∂Θ = ∂̄Θ = 0`. Continuity is not assumed. Positivity alone makes the coefficients measures (M. Riesz extension and Riesz–Markov): there are `σ` and a
  bounded positive semidefinite matrix `H` with `θ_jk = H_jk σ` (M06). No plurisubharmonic potential is used, unlike p. 104. `i∂∂̄u = Θ` means
  `θ_jk = ∂_j∂̄_k u` as distributions (`IsSolution`).
- **D-02 Slices (N-09) (S).** `θ₁₁(·,z₂)`, `θ₂₂(z₁,·)` are kernels that disintegrate `θ₁₁`, `θ₂₂` with respect to Lebesgue measure (`IsSlicing`).
  Existence and a.e. uniqueness are proved without writing `Θ = i∂∂̄u`: apart from the fact that the coefficients are measures (D-01), only closedness,
  `∂̄₂θ₁₁ = ∂̄₁θ₁₂`, and the bound `|Pg| ≤ C m(S)^{1/3}` for the Cauchy transform `P` of `g`, `|g| ≤ 1_S`, are used; they show that
  `θ₁₁(D × N) = 0` if `m(N) = 0` (M07).
- **D-03 Range (N-07).** Theorem 2.1 is proved for all `1 ≤ p < ∞`, with norm estimates in both directions. Theorem 2.4 (quoted in the paper) is
  also proved; it is the case `p = 1`.
- **D-04 Necessity (S), replaces §2.2.** Testing the equation with a Möbius invariant cut-off in `z₁` gives, for every `z₁ ∈ D` and a.e. `w`,
  `θ₁₁(D_{z₁}(ε),w) ≤ C(1-|z₁|²)⁻² ∫_{D_{z₁}(r)} |u(ζ,w)| dm(ζ)`, `ε < r < 1`; averages over hyperbolic discs are bounded on `Lᵖ`, `p ≥ 1` (M08).
  So there is no decomposition (2), no automorphisms, operator `R`, (5)–(7) or regularization of p. 110; `u` need not be plurisubharmonic, and
  `p = 1` is included (N-01, N-06, N-12, N-13, N-16, N-17, N-20).
- **D-05 Weighted kernels.** Theorem 2.5 (Andersson) is not formalized. `mKer`, `tKer`, `qKer`, `hKer` are the analogues of (3) for the weight
  `1-|ζ|²`; the extra decay makes them bounded on `Lᵖ` also for `p = 1`.
- **D-06 Solution formula (S).** `u = M₁[θ₁₁(·,z₂)] + H₁M₂[θ₂₂] + 2Re Θ₀₁(t(ζ₁,z₁)·conj t(ζ₂,z₂))`: three terms instead of eight. There is no kernel
  `k`, so the rewriting of `T̄₁K₂` on p. 111 (N-21) is not needed. *Check by the paper audit*: on the 81 monomials `u` minus this expression is
  `(H₁H₂ - q₁q̄₂ - q̄₁q₂)u`, which is pluriharmonic, with error `4·10⁻¹⁶`. The unweighted counterpart is N-04.
- **D-07 No regularization and no Stokes theorem up to the boundary in the sufficiency part (S).** The formula is verified directly for an arbitrary
  current, by duality with test functions and the representation of D-01. The boundary condition "`t(ζ,z) = 0` when `|ζ| = 1`" of p. 111 is replaced by
  the decay `|t| ≤ Cρ²/|1-ζ̄z|³` and by closedness tested with functions that are not compactly supported but decay at the boundary (cut-offs and
  dominated convergence, M06), so no smoothness of `Θ` up to the boundary is needed. The limits of p. 116 disappear (N-30, N-31).
- **D-08 One-variable potential estimate.** The `Lᵖ` bound uses one-variable estimates and operators in the other variable. Lemmas 2.7 and 2.8 are
  not needed for it; they are proved separately as statements of the paper, Lemma 2.8 for `1 < p` (N-22, N-27).
- **D-09 Extended values.** (1), `μ(D_z)/|D_z|` and `n_V` take values in `[0,∞]`; "belongs to `Lᵖ`" is finiteness of the integral of the `p`-th
  power. Lemma 2.6 is stated for non-negative functions, for `[SFinite μ]` (N-36), with `dμ(x)` in the second hypothesis (N-14).
- **D-10 Corollary 2.3 (N-10).** `V` is given by a function `h ∈ H(D²)`, `h ≢ 0`; "`V` is the zero set of `f`" means `f = gh`, `g` holomorphic
  without zeros. Cousin II on `D²` is thus not formalized. `n_V` counts zeros of the slices with multiplicity. The step the paper omits is proved
  (M12): if `u ∈ Lᵖ` solves `i∂∂̄u = i∂∂̄log|h|`, then `u - log|h|` is pluriharmonic (Weyl's lemma), hence `Re G` with `G` holomorphic, and
  `f = he^G`.
- **D-11 Proposition 2.2** is stated for any family of slices, not only for those of a closed current, and for `1 ≤ p < ∞`.
- **D-12 Not formalized.** Theorem 2.5 and the Remark on `Dⁿ`, `n > 2` (N-11).
- **D-13 Lelong–Poincaré on parallel lines (S).** Instead of quoting the theorem (p. 105), M11 proves, for `ξ = (1,c)`,
  `∫log|h| Σξ_jξ̄_k∂_j∂̄_kφ = ∫ (π/2) Σ_a ord_a h(·, w+c·) φ(a, w+ca) dm(w)`. This one formula gives positivity, the slices of `i∂∂̄log|h|` and
  their invariance under multiplication of `h` by units, from one-variable facts only.
