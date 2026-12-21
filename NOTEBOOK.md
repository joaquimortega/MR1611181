# Formalization notebook

**Source.** J. Ortega-Cerdà, *Zero sets of holomorphic functions in the bidisk*, Ark. Mat. **36** (1998), 103–117 (MR1611181).
The print is authoritative; PDF page N is journal page 102 + N. The TeX preprint has the same formulas, so every entry about a
formula applies to both.

**Verdict.** Theorems 2.1 and 2.4, Proposition 2.2, Corollary 2.3 and Lemmas 2.6 (after correcting a misprint) and 2.7 are right as intended.
Lemma 2.8 needs `1 < p`, which is the standing assumption of its section. Formula (4) = (8) has two wrong signs and `m` in (3) lacks a factor `i`;
this does not affect the proof, which uses only absolute values of the kernels and the value of `L` at the origin. The remaining
entries are misprints, or steps that the paper leaves to the reader and that can be filled in.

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
for the corrected form (with N-01, N-02); the printed form has error 0.61. For the real function `u = 2Re z₁z̄₂`, `u - Πu = 0.02`
and the printed `L[∂∂̄u] = 0.02 - 1.22i` is not even real. Of the 256 choices of signs only two are right, the one above and
`(+,-,+,-,-,+,+,-)`; without the factor `i` of N-02 none is. *Consequences*: none. In (6) all the terms with `T` vanish, and §2.3 uses
only absolute values. High.

**N-04 (S) p. 107, (4).** Since `(1-Q-P+0) = M`, one has `M₁Π⁰₂ + K̄₁T₂ + T̄₁T₂ - M₁P̄₂ = 0` on closed currents, and (4) reduces to four terms,
symmetric under conjugation: `L = Π⁰₁M₂ + M₁I₂ + T̄₁K₂ - T₁K̄₂`. Same check, error `10⁻¹⁵`. High.

**N-05 (C) pp. 106–107, argument of `L`.** `L` is applied to `∂∂̄u` in (2) and Theorem 2.5, but `L[Θ]` is called the solution of `i∂∂̄v = Θ`.
With the kernels of N-02 and N-03 the solution is `L[-iΘ]`. High.

**N-06 (C) pp. 106–107, meaning of (2) in `Lᵖ`.** For general `u ∈ Lᵖ` the integral defining `L[∂∂̄u]` need not converge absolutely, so
"we can extend the decomposition to all `Lᵖ`" defines `L[∂∂̄u]` as `u - Πu`. Likewise "`L[Θ] ∈ Lᵖ` is necessary and sufficient" presupposes a
meaning for `L[Θ]`. Harmless: the paper uses (2) only for `u` smooth up to the boundary. High.

### Statements (pp. 103–105)

**N-07 (C) pp. 103–105, range of `p`.** The abstract says `1 < p < ∞`, Theorem 2.1 `1 ≤ p < ∞`. The proof is for `1 < p` (p. 105); `p = 1`
is Theorem 2.4, quoted from [C], [A], through the Fubini remark on p. 105 (correct, because `|ζ-z|/|1-ζ̄z|` is symmetric and
`|D_z| = πε²(1-|z|²)²/(1-ε²|z|²)²`). The paper's own argument does not cover `p = 1`: the projection `Π` and the kernel
`1/|1-ζ̄z|²` are not bounded on `L¹` (N-22). Corollary 2.3 and Proposition 2.2 do not state a range; both hold for `1 ≤ p < ∞`. High.

**N-08 (T) p. 104.** Printed: `θ₁₁ = Δ_{z₁}u`. With `Θ = i∑θ_ij dz_i∧dz̄_j = i∂∂̄u` one has `θ₁₁ = ∂₁∂̄₁u = ¼Δ_{z₁}u`. Harmless constant. High.

**N-09 (G) p. 104, slices.** Printed: "`θ₁₁(z₁,z₂)` is a positive measure in the first variable, if we fix `z₂`". This holds for almost every `z₂` only:
`u(·,z₂)` is subharmonic or `≡ -∞`, and the second case does occur (`u = log|z₂|`, `z₂ = 0`). The slices, defined for a.e. `z₂`, disintegrate the
measure `θ₁₁` with respect to `dm(z₂)`, and this is all that (1) needs. High.

**N-10 (C) p. 105, Corollary 2.3.** (a) `V` must be taken with multiplicities (a divisor), or `f` be allowed any multiplicities. (b) `n_V(z) = ∞` when a disc of
the cross lies in `V`, which happens for a null set of `z`. (c) If `V` is the divisor of `f`, the slices of `i∂∂̄log|f|` are
`(π/2)∑δ_a`, so (1) is `(π/2)n_V` a.e. (d) The proof also needs that `V` is the divisor of some
`h ∈ H(D²)` (Cousin II on `D²`), and that a solution `u` of `i∂∂̄u = i∂∂̄log|h|` equals `log|h| + Re g`, `g` holomorphic, so that `f = he^g`. High.

**N-11 (G) p. 105, Remark on `Dⁿ`, `n > 2`.** "The same proof can be carried out" is not justified: formula (4) and the Stokes step on
p. 111 are specific to two variables. Not checked here, no error claimed.

### Necessity (pp. 107–110)

**N-12 (T) p. 108, (5).** The factor `1/π²` before the first integral is missing (it is absent also in the next display and in `R`). Harmless. High.

**N-13 (T) p. 108, change of variables.** Printed: `∫ π(ζ,0)u_z(ζ) = ∫ u_z(τ_z(ζ)) dm(ζ)`. Correct: `∫ π(ζ,0)u_z(ζ) dm(ζ) = ∫ u(τ_z(ζ)) dm(ζ)`.
The Jacobian in the next line is right. High.

**N-14 (T) p. 108, Lemma 2.6.** Second hypothesis, printed: `∫ K(x,y)h(x)^p dμ(y) ≤ Ch(y)^p`. Correct: `dμ(x)`. With `dμ(y)` the left side would depend on `x`. High.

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

**N-28 (T) p. 115.** "`dμ = (1-|ζ₁|²)(1-|ζ₂|²)|θ₁₂|dm` and `dμ = (1-|ζ₂|²)²θ₂₂dm` respectively … (11) and (12)": the order is reversed; the first gives (12), the second (11). High.

**N-29 (T) p. 116, after "integrating first in `z₁`".** The integral must also run over `z₂`: `∫_{D²} θ₁₁(D_{ζ₁},z₂)^{p-1}(1-|ζ₁|²)²θ₁₁(ζ₁,z₂) dm(ζ₁)dm(z₂)`. High.

**N-30 (G) p. 116, regularization of `Θ`.** Only a reference to [C] is given for the bound on `Θⁿ`. It can be proved so: let `Θʳ` be the pull-back of `Θ` by `z ↦ rz`, `r < 1`. As `rD_{z₁}(ε) ⊂ D_{rz₁}(ε)` (Schwarz–Pick),
`θʳ₁₁(D_{z₁},z₂) ≤ θ₁₁(D_{rz₁},rz₂)`, whose `Lᵖ` norm is at most `r^{-4/p}‖θ₁₁(D_{z₁},z₂)‖_p`. A convolution at a scale small with respect to `1-r` is an average of small translates and costs a slightly larger `ε`
(Proposition 2.2). High (hand proof, sketch).

**N-31 (C) p. 116, last limit.** "There is a subsequence such that `u_n → u`" means weak convergence in `Lᵖ`, by reflexivity (`1 < p < ∞`); it fails for `p = 1`. High.

**N-32 (C) checked and correct.** The bounds (9) (numerical suprema 1.7 and 3); the two derivative estimates of p. 111 (`∂₁t̄ ∝ 1-(1-a)⁻²`, constant 3 in both); `log ≃ x` for pseudohyperbolic distance `≥ 1/2` (constants 1 and 1.85); (10) from the previous display;
the claim (11)–(13); (16) and the bound that follows; (7) and its consequence; the inequality from [R]; the Jensen steps.

### References and language

**N-33 (E) p. 117, [A].** Printed: *Bull. Soc. Math. France* **109** (1985), 135–154. Correct: *Bull. Sci. Math.* (2) **109** (1985), no. 2, 135–154 (MR0802530). *Why*: so cited by C. Horowitz, *Factorization of functions in generalized
Nevanlinna classes*, Proc. Amer. Math. Soc. 127 (1999), seen through a web search; and volume 104 of *Bull. Soc. Math. France* is 1976 (see [S]), so its volume 109 cannot be 1985. The volume, year and pages are right, the
journal is wrong. High; the MathSciNet record itself was not consulted.

**N-34 (T) p. 117, other references.** [BO] appeared: Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) **24** (1997), no. 3, 571–591 (Numdam). [C]: "fonctions *de* certaines classes" (printed "des"). [Le]: "Fonctionnelles". [S]: "les solutions *de l'opérateur*" (printed "del l'operateur"). [AČ]: "Toeplitz"
(printed "Toepliz"), editor "Marcantognini" (printed "Marcantogini"). [BO], [C], [Le] and [S] were checked on line (Numdam, CiNii): high. [AČ] was not found on line; its two spellings are
corrected from general knowledge: medium.

**N-35 (T) language.** p. 104 "it can expressed" → "it can be expressed"; p. 105 "Fixed `z`" → "For fixed `z`", "the number of points that `V` meets the cross" → "in which"; p. 107 "cancelations", "do not allow to obtain"; p. 110 "the definition … are given".

## 2. Simplifications and divergences of the formalization

Planned design (`blueprint/README.md`, `Defs.lean`, `KernelDefs.lean`, `Statements.lean`); to be updated when the proofs are finished.

- **D-01 Currents.** A closed positive (1,1)-current is given by four linear functionals `θ_jk` on complex test functions, with positivity and `∂Θ = ∂̄Θ = 0`. Continuity is not assumed, since it follows from positivity. `i∂∂̄u = Θ` means
  `θ_jk = ∂_j∂̄_k u` as distributions (`IsSolution`).
- **D-02 Slices (N-09).** `θ₁₁(·,z₂)`, `θ₂₂(z₁,·)` are kernels that disintegrate `θ₁₁`, `θ₂₂` with respect to Lebesgue measure (`IsSlicing`). Existence and a.e. uniqueness are proved from the closedness of `Θ`, without writing `Θ = i∂∂̄u`.
- **D-03 Range (N-07).** Theorem 2.1 is proved for all `1 ≤ p < ∞` by one argument, with norm estimates in both directions. Theorem 2.4 (quoted in the paper) is then the case `p = 1`.
- **D-04 Necessity.** Local argument: test the equation with cut-off functions at the scale of `D_z`, and use the boundedness of averages. It replaces the decomposition (2), the automorphisms, `R`, (5)–(7) and the regularization of p. 110 (N-01, N-06, N-12, N-13, N-16, N-17, N-20).
- **D-05 Weighted kernels.** Theorem 2.5 (Andersson) is not formalized. `mKer`, `tKer`, `qKer`, `hKer` are the analogues of (3) for the weight `1-|ζ|²`; the extra decay makes them bounded on `Lᵖ` also for `p = 1`.
- **D-06 Solution formula.** `u = M₁[θ₁₁(·,z₂)] + H₁M₂[θ₂₂] + 2Re Θ₀₁(t(ζ₁,z₁)·conj t(ζ₂,z₂))`: three terms instead of eight. There is no kernel `k`, hence no Stokes argument (N-21). *Check by this audit*: on the 81 monomials `u` minus this expression is
  `(H₁H₂ - q₁q̄₂ - q̄₁q₂)u`, which is pluriharmonic, with error `4·10⁻¹⁶`. The unweighted counterpart is N-04.
- **D-07 No regularization in the sufficiency part.** The formula is verified directly for an arbitrary current, by duality with test functions, a density representation `θ_jk = H_jk σ` and cut-offs. It replaces the limits of p. 116 (N-30, N-31).
- **D-08 One-variable potential estimate.** The `Lᵖ` bound uses one-variable estimates and operators in the other variable. Lemmas 2.7 and 2.8 are not needed for it; they are proved separately as statements of the paper, Lemma 2.8 for `1 < p` (N-22).
- **D-09 Extended values.** (1), `μ(D_z)/|D_z|` and `n_V` take values in `[0,∞]`; "belongs to `Lᵖ`" is finiteness of the integral of the `p`-th power. Lemma 2.6 is stated for non-negative functions, with `dμ(x)` in the second hypothesis (N-14).
- **D-10 Corollary 2.3 (N-10).** `V` is given by a function `h ∈ H(D²)`, `h ≢ 0`; "`V` is the zero set of `f`" means `f = gh`, `g` holomorphic without zeros. Cousin II on `D²` is thus not formalized. `n_V` counts zeros of the slices with multiplicity.
- **D-11 Proposition 2.2** is stated for any family of slices, not only for those of a closed current, and for `1 ≤ p < ∞`.
- **D-12 Not formalized.** Theorem 2.5 and the Remark on `Dⁿ`, `n > 2` (N-11).
