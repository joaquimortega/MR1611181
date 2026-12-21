# Blueprint: zero sets of holomorphic functions in the bidisk (MR1611181)

Binding design. Paper: `literature/1998Arkiv.pdf` (authoritative; PDF page N = journal page 102+N).
TeX preprint: `literature/bidiscdef.tex` (differs from the print).

## 1. Scope
Theorem 2.1 for **arbitrary closed positive (1,1)-currents** on D² and **all 1 ≤ p < ∞** (the paper
proves 1 < p and cites Charpentier/Andersson for p = 1), with norm estimates; Prop 2.2; Cor 2.3;
Theorem 2.4; Lemmas 2.6, 2.7, 2.8; the kernel inequality of p. 109. Not formalized: Theorem 2.5
(Andersson's formula, replaced by a weighted one), the remark on Dⁿ, n > 2 (unproved in the paper).
Statement-level definitions: `Defs.lean` (frozen). Main statements: listed in `../README.md`
(frozen before the proofs were written; see `scripts/check_statements.py`). Namespace `ZB`.

## 2. Route (0-based indices: coordinate z₁ ↔ 0, z₂ ↔ 1; ρ = 1-|ζ|², a = ζ̄z, all measures Lebesgue)

**Necessity** is local. For a bump χ_z(ζ) = χ(φ_z(ζ)) equal to 1 on D_z(ε), supported in D_z(r), ε<r<1,
|∂∂̄χ_z| ≤ C ρ(z)⁻². For *fixed* z₁, testing with χ_{z₁}(ζ₁)ψ(ζ₂), ψ arbitrary, gives for a.e. z₂
κ₁ z₂ (D_{z₁}(ε)) ≤ C ρ(z₁)⁻² ∫_{D_{z₁}(r)} |u(ζ,z₂)| dm(ζ); by Fubini this holds for a.e. (z₁,z₂).
The averaging operator on the right is bounded on Lᵖ, p ≥ 1. No Riesz decomposition, no regularization.

**Sufficiency** is an explicit solution. With the kernels of `KernelDefs.lean`,

  u(z) = ∫ m(ζ₁,z₁) dκ₁^{z₂}(ζ₁) + ∫_{w∈D} h(w,z₁) ∫ m(ζ₂,z₂) dκ₂^{w}(ζ₂) dm(w)
         + 2 Re Θ₀₁( t(ζ₁,z₁) · conj t(ζ₂,z₂) ).

One-variable facts (all checked numerically by the coordinator):
 (K1) ∂_ζ∂̄_ζ m(·,z) = δ_z - h(·,z); m(ζ,·) - (1/π)log|ζ-·|² harmonic on D, so ∫ m(ζ,z) ∂∂̄φ(z) dm(z) = φ(ζ)
      for φ ∈ C_c^∞(D);
 (K2) ∂_ζ t = q; q(ζ,·), t(ζ,·) holomorphic on D; h = q + q̄ + 2ρ/π, h(ζ,·) harmonic;
 (K3) |q|,|h| ≤ C ρ/|1-a|³, |t| ≤ C ρ²/|1-a|³, |m| ≤ C ρ³/|1-a|³ (1 + log⁺ (1/|φ|)), φ = (ζ-z)/(1-ζ̄z).
      Exact form: π m = [log(1-x)+x+x²/2] + ½ ρ³ t (2A + 2(1-t) + tρ)/A², x = 1-|φ|² = ρ(ζ)ρ(z)/A,
      A=|1-a|², t=|z|² here. (1-t ≤ 2|1-a|, ρ ≤ 2|1-a|, |a|² = t(1-ρ).)
 (K4) B: g ↦ ∫ b(w,·)g(w)dm(w) is bounded on Lᵖ(D), 1 ≤ p < ∞ (Schur with powers of ρ;
      ∫ ρ(w)^α/|1-w̄z|^{β} dm(w) ≤ C ρ(z)^{α+2-β} for α>-1, β>α+2).
Operators on functions F(w,ζ₂) (kernel integrated in its second variable): M=opFst m, H, T, T̄. For
F smooth on D², supported in K×D, K compact:
 (O1) M,H,T,T̄ F smooth on D²; derivatives in the other variable commute with them;
 (O2) only |∂₀Mφ| ≤ Cρ(ζ₁) for test functions φ is needed; the other boundary rates come from the kernel bounds
      (M09 §3);
 (O3) ∂₀∂̄₀ MF = F - HF;  M∂₀∂̄₀F = F;  H∂₀∂̄₀F = 0;
 (O4) H∂₀F = ∂₀T∂₀F;  T∂̄₀F = 0;  T̄∂₀F = 0;  ∂̄₀M∂₀F = F - T∂₀F;  ∂₀M∂̄₀F = F - T̄∂̄₀F.
      (the fourth: integration by parts in w and the kernel identity ∂̄_ζ∂_w S = -∂_w t, where m = L + S
      with L a convolution; no maximum principle and no decay estimate is used.)

Density representation: Θ_jk(φ) = ∫ φ H_jk dσ, σ locally finite on D², H PSD, |H_jk| ≤ 1. Extended closedness
(cutoffs χ_n(ζ₁)χ_n(ζ₂), |∂χ_n| ≤ C/ρ, dominated convergence): for G smooth on D²,
∫ ∂_lG H_jk dσ = ∫ ∂_jG H_lk dσ as soon as ∂_lG, G/ρ_l ∈ L¹(|H_jk|σ), ∂_jG, G/ρ_j ∈ L¹(|H_lk|σ);
likewise for ∂̄.
In the verification one growth condition gives both boundary conditions: |G| ≤ Cρ_jρ_kρ_l. If f ∈ Lᵖ then W = ∫ ρ₀²H₀₀ + ρ₁²H₁₁ dσ < ∞, hence ρ₀ρ₁H₀₁ ∈ L¹(σ).

Verification of i∂∂̄u = Θ (φ test function; pair u with ∂_j∂̄_kφ and use Fubini):
 * (0,0): Θ₀₀(M₀∂₀∂̄₀φ) = Θ₀₀(φ); the other terms vanish (h harmonic, t holomorphic).
 * (1,1): Θ₀₀(M₀∂₁∂̄₁φ) = Θ₁₀(∂₀∂̄₁M₀φ) = Θ₁₁(∂₀∂̄₀M₀φ) = Θ₁₁(φ - H₀φ); Θ₁₁(H₀M₁∂₁∂̄₁φ) = Θ₁₁(H₀φ).
 * (0,1): Θ₀₀(M₀∂₀∂̄₁φ) = Θ₀₁(∂̄₀M₀∂₀φ) = Θ₀₁(φ - T₀∂₀φ);
   Θ₁₁(H₀M₁∂₀∂̄₁φ) = Θ₁₁(∂₀G) = Θ₀₁(∂₁G) with G = T₀∂₀M₁∂̄₁φ, and ∂₁G = T₀∂₀(φ - T̄₁∂̄₁φ);
   Θ₀₁(T₀T̄₁∂₀∂̄₁φ); Θ₁₀-term zero. Sum = Θ₀₁(φ).
 * (1,0): conjugate of (0,1).
No regularization, weak limits, potential of Θ, or Stokes theorem are used.

Lᵖ bounds: one-variable potential estimate ∫_D(∫|m(ζ,z)|dμ(ζ))ᵖ dm(z) ≤ C ∫_D μ(D_z)ᵖ dm(z) (far part: ρ³/|1-a|³
at ζ ≲ average over η∈D_ζ, so ≤ C B[μ(D_·)]; near part, log: Hölder + Fubini as on p. 116 with Prop 2.2); mixed
term by 2ρ₀²ρ₁²|H₀₁| ≤ ρ₀ρ₁(ρ₀²H₀₀+ρ₁²H₁₁), giving B₁∘(potential in z₁) and symmetric.

**Slices**: the second marginal of Θ₀₀ (in the first variable, on compacts) is absolutely continuous. Test
∂̄₁θ₀₀ = ∂̄₀θ₀₁ with χ₁(z₁)χ₂(z₂)Pg(z₂), where Pg is the Cauchy transform of g (∂̄Pg = g); the bound
|Pg| ≤ C m(supp g)^{1/3} shows Θ₀₀(D × N) = 0 if m(N) = 0. Then disintegrate (`condKernel`).

**Zeros** (Cor 2.3): Θ = i∂∂̄log|h|. One Lelong–Poincaré formula on the parallel complex lines
λ ↦ (λ, w+cλ) gives ∫ log|h| Σξ_jξ̄_k ∂_j∂̄_kφ, ξ = (1,c), as an integral over w of (π/2)Σ ord_a φ(a,w+ca);
this yields positivity, the slices (π/2)Σ ord_a δ_a and the invariance under h ↦ gh. log|h| ∈ L¹_loc by
sub-mean values over polydiscs centred at points with h ≠ 0. A solution u differs from log|h| by a
pluriharmonic distribution = Re G a.e., G holomorphic (Weyl's lemma +
`exists_forall_hasFDerivAt_of_fderiv_symmetric`), f = h e^G.

## 3. Modules
| Module | File | Content | Depends | Author |
|---|---|---|---|---|
| – | Calculus | disc, bidisc, second derivatives, exchange of the variables, test functions | – | – |
| M01 | Disc | pseudohyperbolic discs: automorphisms, comparabilities, areas ≃ ρ², inclusions, symmetry, measurability | – | A |
| M02 | Operators | (K4) integral estimate, `lemma26` (Schur), Lᵖ-boundedness of B and of averages, with parameters | M01 | A |
| M03 | Potentials | `proposition22`; one-variable potential estimate; | M01, M02, M04 (only `abs_mKer_le`) | A |
| M04 | Kernels | (K1)–(K3) algebra and bounds | M01 | B |
| M05 | TestOperators | (O1)–(O4) for opFst, transferred to opSnd by swap | M04 | B |
| M06 | Currents | positive functional → measure, density representation, extended closedness, equality of measures from test functions | – | C |
| M07 | Slices | `exists_isSlicing`, `IsSlicing.ae_eq`, link H₀₀σ ↔ κ₁ | M06 | C |
| M08 | Necessity | `necessity` | M01, M02, M07 | C |
| M09 | Sufficiency | definition of u, Lᵖ bound, i∂∂̄u = Θ, `sufficiency` | M02–M07 | D |
| M10 | MainTheorem | `theorem21`, `theorem24` | M03, M08, M09 | D |
| M11 | LogModulus | the current i∂∂̄log|h|, its slices | Defs only | E |
| M12 | ZeroVarieties | pluriharmonic Weyl lemma, `corollary23` | M07, M10, M11 | E |
| M13 | PaperLemmas | Lemma 2.7 (measure form), `lemma28`, inequality of p. 109 | M01, M02, M03, M06, M07 | A |

### Interface contract (exact names; authors implement these, and may only change them by agreement in "Requests")
M01: `mem_pdisc_comm`, `measurableSet_pdisc`, `volume_pdisc_le/_ge` (∃ constants, · ρ²), `rho_le_of_mem_pdisc`,
 `norm_one_sub_le_of_mem_pdisc` (|1-ζ̄w| ≃ |1-η̄w| for η∈D_ζ), `exists_pdisc_subset` (z∈D_ζ(δ) → D_z(δ) ⊆ D_ζ(ε), some δ>0).
M02: `lintegral_bKer_rpow_le {p} (hp : 1 ≤ p) : ∃ C : ℝ≥0, ∀ g : ℂ → ℝ≥0∞, Measurable g → ∫⁻ z in disc,
 (∫⁻ w in disc, bKer w z * g w)^p ≤ C * ∫⁻ z in disc, g z ^ p`; `lintegral_average_rpow_le` (same for
 ρ(z)⁻² ∫_{D_z(r)} g).
M03: `lintegral_potential_rpow_le (hp) (hε0) (hε1) : ∃ C : ℝ≥0, ∀ μ : Measure ℂ, SFinite μ → μ discᶜ = 0 →
 ∫⁻ z in disc, (∫⁻ ζ, ‖mKer ζ z‖ₑ ∂μ)^p ≤ C * ∫⁻ z in disc, μ (pdisc ε z)^p` and the same for
 `ENNReal.ofReal (rho ζ ^ 3 / ‖1 - conj ζ * z‖^3)` (`lintegral_cubePotential_rpow_le`).
M04: `mKer_eq`, `abs_mKer_le`, `abs_hKer_le`, `norm_tKer_le`, `dz/dzbar` identities.
M05: a predicate `FstCompact F` (F smooth on D², ∃ K ⊆ disc compact, F(w,·)=0 for w ∉ K) and the lemmas (O1)–(O4),
 stated with `dz`, `dzbar`, `opFst`, `opSnd`; the bound of `∂₀Mφ`.
M06: `ClosedPositiveCurrent.exists_density : ∃ (σ) (H : Fin 2 → Fin 2 → ℂ × ℂ → ℂ), IsDensity Θ σ H`;
 `IsDensity.integral_dz_eq`, `IsDensity.integral_dzbar_eq` (extended closedness);
 `measure_eq_of_forall_testFunction`.
M07: `IsSlicing.lintegral_left` : ∫⁻ F · ‖H₀₀‖ₑ dσ = ∫⁻ z₂ in disc, ∫⁻ ζ, F(ζ,z₂) ∂κ₁ z₂ for measurable F ≥ 0; `_right`.
M11: `logCurrent h hh h0 : ClosedPositiveCurrent`, `isSolution_logCurrent`, `ae_slice_eq` (a.e. κ₁ z₂ S = (π/2) zeroCount).

## 4. Conventions
Lean v4.37.0-rc2, Mathlib a7bad5ae, Tau Ceti b1f62893 (`.lake/packages/TauCeti`, Apache-2.0; import single modules,
search it first: Wirtinger calculus, Weyl's lemma, Pompeiu/Newtonian potentials, Schur test, distributions, Osgood/Hartogs).
Positive quantities in ℝ≥0∞; signed ones in ℝ/ℂ. Every file is a `module` with `public import`s, header and docstring as in
`Defs.lean`, ≤ 1500 lines, lines ≤ 100, declarations ≤ 100 lines. No axiom, native_decide, linter suppression.
