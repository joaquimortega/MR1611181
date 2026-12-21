# Referee report rv2: M01–M05, M13 and NOTEBOOK.md

Reviewed at commit e625f7b. The library builds; the only `sorry`s are the three in `Statements.lean`. `#print axioms` of `lemma26`,
`lemma27`, `lemma28`, `p109_inequality`, `proposition22`, `lintegral_potential_rpow_le`, `exists_hasDecay` and `exists_mixedG_bounds` gives only
propext, Classical.choice, Quot.sound.

## 1. Verdicts
| Module | Verdict |
|---|---|
| M01 Disc | accept |
| M02 Operators | accept; minor 1, 3 |
| M03 Potentials | accept; minor 4 |
| M04 Kernels | accept; minor 2, 5 |
| M05 TestOperators | accept; minor 2, 4 |
| M13 PaperLemmas | accept; minor 4 |
| NOTEBOOK.md | accept with changes: N-11 and N-33 updated, small additions to N-03, N-06, N-07/N-31, N-14, one new entry N-36 |

No blockers, no majors.

## 2. Faithfulness of the pinned lemmas
* **`lemma26`** (p. 108). Faithful, with `dμ(x)` in the second hypothesis (N-14); the constant `C ^ p` for p-th powers is "norm ≤ C". Differences, all
  harmless: values in ℝ≥0∞ (signed f follows from |Tf| ≤ T|f|), `C` may be 0 or ∞. `[SFinite μ]` is an extra hypothesis, but it is
  **not redundant**: for an arbitrary measure space the printed lemma is false (N-36 below). `hh0`, `hh1` are the meaning of
  "positive function"; they could be weakened to a.e., with no benefit.
* **`lemma27`** (p. 112). Faithful. Total variation of θ₁₂ = `‖H 0 1‖ₑ σ`, for every density representation and every slicing; covers p = 1. I found no
  redundant hypothesis.
* **`lemma28`** (p. 113). Faithful for 1 < p; `1 < p` is necessary (N-22). Nothing is assumed on μ (σ-finiteness on D² is deduced, correctly). At ζ₂ = z₂ the Lean
  kernel is finite where the print has +∞. As μ is σ-finite on D², this matters for countably many z₂ only, hence not for the conclusion. The `ENNReal.ofReal` truncates
  nothing: the logarithm is ≥ 0 on D².
* **`p109_inequality`** (p. 109). Faithful. `ζ ≠ z` is needed in Lean (at ζ = z the left side is 0 + 1).
* **`proposition22`** (p. 105). Faithful to ϰ_ε = θ₁₁(D_{z₁}(ε), z₂), for any slice kernel. `δ < ε` is as printed. The estimate behind it,
  `lintegral_measure_pdisc_rpow_le`, has no order between δ and ε. `1 ≤ p` is the range of Theorem 2.1.

## 3. Findings
All are **minor**. Unused and duplicated declarations were computed from the environment (constants used by types and proofs), not by text search.

1. **Unused import.** `Operators.lean` line 9, `TauCeti.MeasureTheory.Integral.SchurTest`: the file compiles without it. Fix: delete it, or use it:
   `exists_lintegral_le_of_col` is the case p = 1, A = ∞ of `TauCeti.lintegral_rpow_lintegral_mul_le`. Lemma 2.6 itself (with weight h) is not in that file,
   which only has the unweighted test.
2. **Duplicated lemmas** (the first six pairs have identical types):
   * `Kernels.norm_sq_sub_norm_sq` = `Disc.sq_norm_sub_sq_norm`; keep the one in `Disc`;
   * `Kernels.one_sub_ne_zero` = `Necessity/Cutoff.one_sub_conj_mul_ne_zero`; keep one, in `Disc`;
   * `LogModulus/Basic.isOpen_unitDisc` = `Disc.isOpen_disc`;
   * `LogModulus.fderiv_swap` = `Currents/TestFunctions.fderiv_comp_swap_apply`; also `TestOperators/Basic.fderiv_comp_swap`, the same with `F ∘ Prod.swap`;
   * `testDz_eval`, `testDzbar_eval` (Currents) = `testDz_apply`, `testDzbar_apply` (LogModulus/Levi); none of the four is used;
   * `TestOperators/Basic.mem_bidisc` = `Currents/TestFunctions.mem_bidisc_iff`;
   * the same up to a coercion: `LogModulus/Basic.mem_bidisc_iff_disc` (unused) and the previous pair; `swap_mem_bidisc` (TestOperators) and `swap_mem_bidisc_iff` (Currents);
   * `Kernels.rho_snd_le_two_mul` is `rho_le_two_mul` after `norm_one_sub_comm`.
   Fix: put `mem_bidisc`, `swap_mem_bidisc`, `fderiv_comp_swap` in one low module (`Disc` or a new `Bidisc`).
   No theorem of the library has literally the same type as one of Mathlib or of the Tau Ceti modules it imports. This does not detect restatements in another form.
   Tau Ceti also has `Analysis/Complex/Conformal/PseudoHyperbolic` (`pseudoHyperbolicExpr`, not imported). It overlaps with `norm_one_sub_comm` and
   `one_sub_ne_zero`; I did not find there the inclusions and area bounds of M01. Not worth a change.
   `dz₁`, `dzbar₁`, `HasWirtAt` (M04) and `ddbar`, `conjWirtingerDeriv` (M08) are two one-variable Wirtinger calculi. One bridging lemma would do.
3. **Never used, and not final statements** (M09, M10 are missing, so I separate them).
   * Probably dead: `pdisc_subset_of_mem` (in the README contract; the proofs use `exists_pdisc_subset`), `self_mem_pdisc`, `measurable_bKer_comp`, `lintegral_average_rpow_le`
     (only its primed form is used), `uKer_ne_zero`, `HasWirtAt.unique`, `conj_kerH`, `kerL_eq`, `dzbar_dzbar_comm`, `opSnd_congr`, `conj_opSnd`, `SndCompact.star`, `SndCompact.contDiffOn`,
     `HasDecay.dz_opFst_tKer`, `HasDecay.dzbar_opFst_tKer`. Outside my modules: `norm_dz_le`, `dzbar_conj_comp`, `ddbarFunctional_apply`, `coe_testDz`, `shear_apply`.
   * Presumably for M09/M10 (check at integration): `lintegral_potential_rpow_le`, `lintegral_kernel_rpow_le_snd`, `lintegral_bKer_rpow_le_fst/_snd`, `measurable_{m,h,t}Ker`, the `mixedG` lemmas,
     `exists_opFst_kerM_bounds`, `exists_product_bounds`, `exists_lintegral_kernel_le`, `integrable_opFst_kerM`, `contDiffOn_opFst_kerH`, `dz_one_opFst_kerH`, the `opSnd_*` identities,
     `HasDecay.opSnd_kerH`, `HasDecay.dzbar_opSnd_kerM`, `IsDensity.integral_dzbar_eq`, `IsDensity.aestronglyMeasurable_mul`, `IsSlicing.ae_eq`.
4. **Documents out of date.** The "Lean statements" of M01, M02, M03, M13 agree with the code word for word (141 of 141). But:
   * M03, header and Requests: `Stub/A.lean` no longer exists; the status should be "no `sorry`".
   * M13, header and Requests: the same for "uses the stubs of M06 and M07".
   * M05, Requests: refers to `Stub/D.lean`, not in this tree; M04 and M05 have no list of Lean statements, unlike the others.
   * README §2 (O2), (O4): the C¹/C² norms and the maximum principle are not what M05 does. README §3, row M13: add M03, M07. README, contract of M03: `[SFinite μ]` is an
     explicit arrow in the code.
5. **M04_Kernels.md, NOTEBOOK candidates**, says "p. 107 (3) …: no mistake". This contradicts N-02. Fix: "the bracket of m is right; the factor i is missing, see N-02".

## 4. Audit of NOTEBOOK.md
Own scripts, written without looking at `fixed/audit`. One-variable integrals by Gauss–trapezoidal quadrature after moving the singularity to 0 with a disc automorphism; wedge
products by an explicit permutation sign in the exterior algebra. Point z = (0.4+0.3i, -0.25+0.55i), the 81 monomials with exponents ≤ 2.

### Formula corrections
| Entry | Result | Own check |
|---|---|---|
| N-01 | confirmed | ∫π(ζ,z)dm = π² to 10⁻¹⁴ |
| N-02 | confirmed | u = \|z₁\|²: u-Πu = -0.25, printed +0.25i, with the factor i -0.25. Neither the argument i∂∂̄u nor a factor -i saves the printed signs |
| N-03 | confirmed | printed: error 0.60 (also with the factor i); corrected: 1.6·10⁻¹⁴. Of the 256 sign patterns exactly two work, those of the entry; none without the factor i |
| N-04 | confirmed | four-term form: 1.5·10⁻¹⁴. The eight terms have rank 7 on closed forms, which explains the two patterns |
| N-05 | confirmed | ∂∂̄u = -iΘ |
| N-08, N-12, N-13, N-16, N-19 | confirmed | by hand |
| N-14 | confirmed, with an addition | see N-36 |
| N-15 | confirmed | conditions re-derived: βq > -1, βp > -3, β < 0 |
| N-17 | confirmed | error 1.7·10⁻¹⁴ |
| N-18 | confirmed | 2·10⁶ points, no violation beyond rounding |
| N-21 | confirmed | corrected identity: 9·10⁻¹⁴; printed, with either sign of D: 4.6 |
| N-23 | confirmed | ratios 0.980, 0.575, 0.047; also 0.988 at ζ = z = 0.9, ε = 0.1, so not only near the boundary |
| N-24, N-25, N-26, N-28, N-29 | confirmed | against the page images |
| N-32 | confirmed | suprema: m 1.61 (random sample, compatible with 1.7), t 3.00, derivatives 3.00 and 2.99, log/x in [1, 1.85] |

*N-03, the signs.* By hand: dζ̄₁∧dζ₂∧dζ₁∧dζ̄₂ has an even permutation, as dζ₁∧dζ̄₁∧dζ₂∧dζ̄₂ = -4dm, and dζ₁∧dζ̄₂∧dζ₂∧dζ̄₁ an odd one. So the terms T̄₁K₂, K̄₁T₂ (with θ₁₂, θ₂₁) keep the sign of the scalar
product, and T̄₁T₂, T₁K̄₂ change it. Suggested sentence: *(4) is correct if A₁B₂ is read as the product of the scalar operators acting on the coefficients, and wrong with the definition by wedge products
printed on p. 106.* This is the probable origin of the slip. The entry should also give z₂ for "0.02" and "0.02 - 1.22i"; at my point the values are 0.13 and 0.13 - 1.18i.

*N-21.* With ∂₂ℓ = -(1-|z₂|²)/((1-ζ₂z̄₂)(ζ₂-z₂)) one gets F∂₂ℓ = -(1-|ζ₂|²)/((1-ζ̄₂z₂)(ζ₂-z₂)), and ∂₁θ₂₂ = ∂₂θ₁₂ gives the identity of the entry. "Wrong sign" is relative to the other two terms, which share a constant; the
print omits constants, but no common constant repairs it.

### Classes E and G
* **N-09 (G)** confirmed.
* **N-20 (G)** confirmed.
* **N-22 (G)** confirmed: -cπ log(1-r²)/r² = 6.44, 12.56, 19.56. With the mass at (r,0) one may take c = ∫_D(1+log|z₂|⁻²)dm = 2π. The L¹ norm of the hypothesis is bounded in r (0.85 at 0.9, 0.75 at 0.999, one variable, ε = 1/2). The sum
  Σ2⁻ᵏδ_{(r_k,0)} is a counterexample, as norms in L¹ of positive functions add. For p = 1.1, 1.5, 2, 3 the ratio of the norms stays bounded (r = .9 to .9999: 5.5–13.4, 2.4–2.8, 1.56–1.62, 1.09–1.10).
  As p. 105 excludes p = 1 explicitly, this is an omission in the statement, not an error of the paper.
* **N-27 (G)** confirmed.
* **N-30 (G)** confirmed: θʳ₁₁(D_{z₁},z₂) = θ₁₁(rD_{z₁},rz₂), and the real dimension 4 gives r^{-4/p}.
* **N-33 (E)** confirmed, now from a primary source. Numdam, the archive of *Bull. Soc. Math. France*: tome 109 is **1981** and 1985 is tome **113**; neither has an article by Andersson or one on pages 135–154.
  So the printed reference cannot be right. That the journal is *Bull. Sci. Math. (2)* 109 (1985), no. 2 rests on the list of references of C. Horowitz, Proc. Amer. Math. Soc. 127 (1999) (with MR0802530), seen through a web search only: the AMS page refused access.
  The wrong name is widespread (the paper [BO] itself, on Numdam; W. Alexandre, HAL hal-01272910), so a citation count proves nothing. Status: "journal wrong": certain; "Bull. Sci. Math.": high. Drop the argument by [S].
* **N-11 (G): the status changes.** See below.

### N-11: the Remark on Dⁿ
*Correct in the entry*: the paper's formula (4) and its Stokes step are written for two variables, and the paper gives no argument for n > 2.
*To be corrected*: "not checked, no error claimed" can be replaced by "**true; a proof by the weighted method is sketched below, not formalized**".

**Necessity**, all n, 1 ≤ p < ∞. The local argument of D-04 fixes all variables but z_i; the averaging operator in z_i is bounded on Lᵖ. Nothing depends on n.

**Sufficiency**, all n, 1 ≤ p < ∞. Let M, H, T, Q be the one-variable operators of D-05, acting on functions of z, and C the integral against 2ρ/π. Then
I - H = M∂∂̄, H = Q+Q̄+C, Q = -T∂, Q̄ = -T̄∂̄.
1. For v smooth on the closed polydisc, v - H₁⋯H_n v = Σ_i H₁⋯H_{i-1}M_i ∂_i∂̄_i v.
2. Expand H₁⋯H_n in words in Q, Q̄, C. The words without Q̄ or without Q add up to a pluriharmonic function Pv. Every other word has a Q_j and a Q̄_k, j ≠ k, and
   Q_jQ̄_k = T_jT̄_k∂_j∂̄_k. So v - Pv = Σ_i H₁⋯H_{i-1}M_iθ_ii + Σ_words T_jT̄_k(other letters)θ_jk, an explicit operator of Θ.
   *Check* for n = 3, on 125 monomials: error 1.1·10⁻¹⁴.
3. Bounds. H, Q, C are dominated by the kernel b, bounded on Lᵖ. The terms with M_i are the one-variable potential estimate. For the words use |t_jt_k| ≲ ρ_j²ρ_k²/(d_j³d_k³), with d = |1-ζ̄z|, and
   2ρ_jρ_k|θ_jk| ≤ ρ_j²θ_jj+ρ_k²θ_kk: this gives b_k times the cube potential in z_j, and conversely. All are bounded by ‖θ_ii(D_{z_i},·)‖_p.
4. General Θ: dilate and regularize as in N-30 (now with r^{-2n/p}). The solutions u_m are plurisubharmonic and bounded in Lᵖ, so a subsequence converges in L¹_loc; Fatou gives u ∈ Lᵖ.

So the condition of the Remark is right, and the Stokes step is not needed. The corollary on zeros follows as for n = 2 (Cousin II holds on Dⁿ).
*Not established*: that the paper's own formula and its Stokes step extend, which is what "the same proof" says. Steps 1–4 are a sketch, checked numerically only in step 2.

### Other additions
* **N-06**: for u plurisubharmonic in Lᵖ, 1 < p, which is the case stated before (2), §§2.2–2.3 give (11)–(13) ∈ Lᵖ, so the integral of L[∂∂̄u] converges absolutely for a.e. z. The objection holds only for a general u ∈ Lᵖ, where ∂∂̄u is just a distribution.
* **N-07, N-31**: weak compactness fails for p = 1, but the limit step does not need it: the u_n are plurisubharmonic and bounded in L¹, so a subsequence converges in L¹_loc. The obstacle at p = 1 is only the unweighted kernels.
* **N-10, N-34, N-35**: N-10 confirmed by hand; N-35 confirmed on the page images. For N-34 I checked only the printed forms, not the corrected references. [BO] = Ann. Scuola Norm. Sup. Pisa (4) 24 (1997), no. 3, p. 571, was seen on Numdam.

### New entry
**N-36 (C) p. 108, Lemma 2.6, "measure space".** The measure must be σ-finite (or s-finite) for Tonelli's theorem. For an arbitrary measure space the lemma, even with N-14, is false.
*Example*: let M ⊂ ℝ/ℤ be a meagre Borel set of full Lebesgue measure. Let X be the disjoint union of A = ℝ/ℤ, with the Borel measure that is 0 on meagre sets and ∞ on the others, and B = ℝ/ℤ with Lebesgue measure. Put
K(x,y) = 1 if x ∈ A, y ∈ B, x-y ∈ M, and K = 0 otherwise. With h = 1, C = 1: for x ∈ A the first integral is |x-M| = 1; for y ∈ B the second is the measure of the meagre set y+M, that is 0; all the others are 0. But for f = 1_B
one has ‖f‖_p = 1 and Tf = 1 on A, so ‖Tf‖_p = ∞. Harmless: the lemma is used for Lebesgue measure. High (hand proof). In Lean: `[SFinite μ]`; mention it in D-09.
