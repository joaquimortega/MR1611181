# Quality pass (Tau Ceti filters)

Pass of December 2026 on the finished library, branch `qp/qp`, after merging the reviews rv1 and
rv2. Criteria as in the companion project `MR5032577`. `Defs.lean` was not changed.

## Review findings applied
* rv1 F2, F3: docstrings of `lemma28`, `lemma26`, `proposition22`, `corollary23` (also of `theorem21`,
  `theorem24`). F4: `blaschke_iff_condition_one` in `MainTheorem.lean`, listed with Theorem 2.4 in
  `scripts/extract_statements.py`. F6-F8: module documents, README §2, §3; duplicates merged.
  F5 had been done before; F1 needs no change.
* rv2: unused `SchurTest` import removed; duplicated lemmas merged; dead declarations removed; stub
  mentions in M03, M05, M13 removed; the "no mistake" sentence on formula (3) in `M04_Kernels.md`
  corrected (factor `i`, N-02). `NOTEBOOK.md` was left to another agent, so the additions rv2
  proposes for it (N-36 and others) are not made here.

## Q1. Duplicates of Mathlib / Tau Ceti
Changed: `norm_one_sub_comm` was Tau Ceti's `Complex.norm_one_sub_conj_mul_comm`.

Checked with `exact?` (Mathlib and the Tau Ceti modules imported by the project, project not
imported, `maxHeartbeats 100000`) only on the 53 theorems whose statement mentions no project
constant. That search gave this one hit; 13 runs timed out and a few pretty-printed statements did
not elaborate. **Not checked:** the theorems that mention a project definition (including `disc`,
`rho`, `dz`), the definitions, and Tau Ceti modules that the project does not import.

Kept: the one-variable `dz₁`, `dzbar₁`, `HasWirtAt` of M04 beside Tau Ceti's `wirtingerDeriv`,
`conjWirtingerDeriv` used in M06 and M08 (rv2: one bridging lemma would do; not done, the
statement-level `KernelDefs` fix the first).

## Q2. Duplicates inside the project
* New module `Calculus.lean` (imports only `Defs`): openness and membership for disc and bidisc,
  `hess` and the commutation of `∂_j`, `∂̄_k`, the exchange of the variables (`fderiv_comp_swap`,
  `dz_comp_swap`, `swapTest`), `testDz_apply` and its companions, `prodTest`.
* It replaces two parallel calculi (`LogModulus/Lines`: global `C²`; `TestOperators/Basic`: smooth on
  `D²`) by pointwise lemmas under `ContDiffAt ℝ 2`: `dz_dz_comm`, `dz_dzbar_comm`, `dzbar_dzbar_comm`.
* `tensorTest` is now defined as a `prodTest`; `testSwap` is `swapTest`.
* `one_sub_conj_mul_ne_zero` is in `Disc`; `Kernels` uses `sq_norm_sub_sq_norm` and `rho_le_two_mul`.

Duplicates were found from the reviews and by name and keyword search. No automatic comparison of
all pairs of statements was made in this pass.

## Unused declarations
Computed from the environment: what is reachable, by constants used in types and proofs, from the
14 main theorems and `Defs`. What remains unreachable are `rfl` lemmas used through `simp`/`rw`
(`testDz_apply`, `testDzbar_apply`, `coe_testDz`, `opSnd_eq`, `kerL_eq`, `conjTest_apply`,
`ddbarFunctional_apply`).

The largest removal is in `TestOperators/Decay.lean`: the general decay estimates (O2)
(`KernelBounds`, `HasDecay`, the function `mixedG` and the product bounds) were no longer used, since
M09 bounds the kernels itself. Only `∂₀Mφ = O(ρ)` (`exists_norm_dz_opFst_kerM_le`) remains.

## Q3. Hypotheses
`#lint` (`unusedArguments`) and the unused-variables linter with `analyzeTactics`: one unused
instance, `[SFinite μ]` of `lintegral_rpow_prod_snd_le`, removed. `IsDensity.diagMeasure` took a
dummy hypothesis `_h`; it is now `diagMeasure σ H j`. `scripts/check_binders.py`: 0 binders.
**Not checked:** hypotheses that are used but implied by others (no systematic test).

## Q4. Section variables
No finding (build and `#lint` are clean).

## Q5. Proofs over 100 lines
None. The longest declaration, `exists_isSliceKernel`, has 100 lines with its docstring.

## Mechanical checks on the final tree
* `scripts/lbuild ZeroSetsBidisk ZBSolution`: no error, no warning. `ZBChallenge` builds with only
  its 14 intended `sorry`s.
* `#lint in ZeroSetsBidisk`, 14 linters: 0 errors in 764 declarations.
* No `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint`, `have _ :=` in the library; no
  trailing whitespace; every file, the root and `ZBSolution.lean` included, has the header.
* `#print axioms` of the 14 main theorems: `propext`, `Classical.choice`, `Quot.sound`.
* `scripts/extract_statements.py`, `scripts/make_challenge.py` rerun: 14 theorems.
* The comparator itself (`lake comparator`) was not run.

## `check_statements.py scaffold-reviewed .`
No main theorem and nothing in `Defs.lean` changed. All reported items are helpers. The script keys on
the bare name, so it also reports as REMOVED or CHANGED lemmas that only moved or share a name.

Changed statements: `lintegral_rpow_prod_snd_le` (instance dropped); `lintegral_average_rpow_le` (now the
former primed version, for a.e. measurable `g`; the version for measurable `g` is gone); the
commutation lemmas (pointwise, `ContDiffAt`).

Helpers removed (names as before this pass):
* `Currents`: `IsDensity.aestronglyMeasurable_mul`, `swap_mem_bidisc_iff`.
* `Currents/TestFunctions`: `mem_bidisc_iff`, `dzbar_conj_comp`, `norm_dz_le`, `testDz_eval`,
  `testDzbar_eval`, `fderiv_comp_swap_apply`, `swap_smul'`.
* `Disc`: `norm_one_sub_comm`, `self_mem_pdisc`, `pdisc_subset_of_mem`.
* `Kernels`: `HasWirtAt.unique`, `one_sub_ne_zero`, `uKer_ne_zero`, `norm_sq_sub_norm_sq`,
  `rho_snd_le_two_mul`, `norm_qKer_le`.
* `LogModulus*`: `testSwap`, `fderiv_swap`, `isOpen_unitDisc`, `mem_bidisc_iff_disc`, `measurable_bidisc`,
  `shear_apply`, `fderiv_comb`, `dz_eq_comb`, `dzbar_eq_comb`, `dz_comm`, `dzbar_comm`, `dz_comm_dzbar`.
* `Operators`, `Potentials`: `lintegral_average_rpow_le'`, `lintegral_bKer_rpow_le_fst`,
  `lintegral_bKer_rpow_le_snd`, `lintegral_kernel_rpow_le_snd`.
* `Slices`, `Sufficiency`: `IsDensity.diagMeasure` (renamed), `opSnd_eq_opFst`.
* `TestOperators/Basic`: `fderiv_fderiv_apply`, `fderiv_fderiv_symm`, `dz_one_eq`, `dz_zero_eq`,
  `dzbar_one_eq`, `dzbar_zero_eq`, `SndCompact.{contDiffOn, dz, dzbar, star}`, `opSnd_comp_swap`,
  `opSnd_congr`.
* `TestOperators/Decay`: `dzbarT`, `dzbar_zero_opFst_kerM_eq`, `dzbar_zero_opFst_tKer`, `KernelBounds`,
  `one_add_log_le`, `exists_kernelBounds`, `exists_lintegral_kernel_le`, `DecayBound`, `DecayBound.snd`,
  `HasDecay` and `HasDecay.opSnd_*`, `dz_opSnd_kerM`, `dzbar_opSnd_kerM`, `SuppFst.opSnd`,
  `exists_hasDecay`, `exists_bound_testFunction`, `exists_opFst_kerM_bounds`, `mixedG`,
  `fstCompact_opSnd_kerM_dzbar`, `contDiffOn_mixedG`, `dz_zero_mixedG`, `dz_one_mixedG`,
  `exists_mixedG_bounds`, `exists_product_bounds`.
* `TestOperators/Identities`: `integrable_opFst_kerM`, `contDiffOn_opFst_kerH`, `conj_kerH`,
  `dz_one_opFst_kerH`, `dz_dzbar_opSnd_kerM`, `opSnd_kerH_dz_dzbar`, `opSnd_kerH_dz_eq`,
  `dzbar_opSnd_kerM_dz`.
