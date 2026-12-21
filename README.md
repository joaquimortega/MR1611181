# Zero sets of holomorphic functions in the bidisk — Lean 4 formalization

A Lean 4 / Mathlib formalization of

> J. Ortega-Cerdà, *Zero sets of holomorphic functions in the bidisk*, Ark. Mat. **36** (1998), 103–117, MR1611181.

**Theorem 2.1.** Let `Θ` be a closed positive (1,1)-current on the bidisc `D²` and `1 ≤ p < ∞`. The equation `i∂∂̄u = Θ`
has a solution `u ∈ Lᵖ(D²)` if and only if `f(z₁,z₂) = θ₁₁(D_{z₁}, z₂) + θ₂₂(z₁, D_{z₂})` is in `Lᵖ(D²)`, where `D_z` is
the pseudohyperbolic disc of centre `z` and a fixed radius `ε`.
**Corollary 2.3.** A zero variety `V` is the zero set of a holomorphic `f` with `log|f| ∈ Lᵖ(D²)` if and only if the number
`n_V(z)` of points of `V` on the cross centred at `z` is in `Lᵖ(D²)`.

## Status

**Complete: no `sorry`.** The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`, and are checked by
`lake comparator` against the self-contained file [`ZBChallenge.lean`](ZBChallenge.lean) (see [`comparator/`](comparator/README.md)).

| Paper | Lean (namespace `ZB`) | File |
|---|---|---|
| slices `θ₁₁(·, z₂)`, `θ₂₂(z₁, ·)` (p. 104) | `exists_isSlicing`, `IsSlicing.ae_eq` | `Slices.lean` |
| **Theorem 2.1**, all `1 ≤ p < ∞` | `theorem21` | `MainTheorem.lean` |
| necessity, `‖f‖_p ≤ C‖u‖_p` (§2.2) | `necessity` | `Necessity.lean` |
| sufficiency, `‖u‖_p ≤ C‖f‖_p` (§2.3) | `sufficiency` | `Sufficiency.lean` |
| Proposition 2.2 (Luecking) | `proposition22` | `Potentials.lean` |
| **Corollary 2.3** | `corollary23` | `ZeroVarieties.lean` |
| Theorem 2.4 (Charpentier) and the remark after it | `theorem24`, `blaschke_iff_condition_one` | `MainTheorem.lean` |
| Lemma 2.6 (Schur) | `lemma26` | `Operators.lean` |
| Lemma 2.7, Lemma 2.8, inequality of p. 109 | `lemma27`, `lemma28`, `p109_inequality` | `PaperLemmas.lean`, `PaperLemmas/Lemma28.lean` |

Not formalized: Theorem 2.5 (Andersson's formula, replaced by a weighted one) and the Remark on `Dⁿ`, `n > 2`.

## Scope and fidelity

- `Θ` is an **arbitrary** closed positive (1,1)-current: its coefficients are linear functionals on test functions, with
  positivity and `dΘ = 0`. That they are measures, and that the slices exist for a.e. point, are theorems.
- The equation `i∂∂̄u = Θ` is in the sense of distributions.
- In Corollary 2.3, `V` is the zero divisor of a given holomorphic `h ≢ 0`, and "`V` is the zero set of `f`" means `f = g h`
  with `g` holomorphic without zeros. That every divisor of `D²` is of this form (Cousin II) is not formalized.

## The proof is not the printed one

- **Necessity** is local: `Θ` is tested with Möbius-invariant cut-offs, which gives
  `θ₁₁(D_{z₁}, w) ≤ C (1-|z₁|²)⁻² ∫_{D_{z₁}(r)} |u(ζ, w)| dm(ζ)` for a.e. `(z₁, w)`.
- **Sufficiency** is an explicit solution. The kernels (3) of the paper are replaced by their analogues for the weight
  `1-|ζ|²`, and with these (`KernelDefs.lean`)

      u(z) = ∫ m(ζ₁,z₁) θ₁₁(dζ₁,z₂) + ∫ h(w,z₁) ∫ m(ζ₂,z₂) θ₂₂(w,dζ₂) dm(w) + 2 Re ∫ t(ζ₁,z₁) t̄(ζ₂,z₂) θ₁₂(ζ)

  solves `i∂∂̄u = Θ`. The closedness of `Θ` is used against functions that vanish at the boundary without compact support.
- There is no regularization, weak limit, Stokes theorem or potential of `Θ`. The weighted kernels are bounded on `Lᵖ` for
  all `1 ≤ p < ∞`, so the case `p = 1`, which the paper quotes from Charpentier and Andersson, is included.

## Errata

[`NOTEBOOK.md`](NOTEBOOK.md) records the mistakes, gaps, clarifications and simplifications found in the paper. The main
results are correct. The main items: two wrong signs in formula (4)=(8) (harmless for the proof), Lemma 2.8 needs `1 < p`,
the constant in a sub-mean inequality on p. 113, and the slices are measures only almost everywhere. A corrected version of
the paper is [`fixed/zero_sets_bidisk_fixed.pdf`](fixed/zero_sets_bidisk_fixed.pdf).

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893` (pinned in `lakefile.toml`).

```sh
lake exe cache get
lake build ZeroSetsBidisk
```

## Repository

| Path | Content |
|---|---|
| `ZeroSetsBidisk/Defs.lean` | the statement-level definitions (imports only Mathlib) |
| `ZeroSetsBidisk/` | the formalization, one file or folder per module |
| `blueprint/` | design (`README.md`), one document per module, guides, `QUALITY_PASS.md` |
| `reviews/` | the two independent reviews |
| `ZBChallenge.lean`, `ZBSolution.lean`, `comparator/` | self-contained statements and comparator check |
| `NOTEBOOK.md`, `fixed/` | errata and corrected paper |
| `formalization.yaml` | metadata |

Directed by J. Ortega-Cerdà, author of the paper; produced by a multi-agent run in Claude Code (see `formalization.yaml`).
License: Apache-2.0.
