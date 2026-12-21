# Checking the main results with comparator

`lake comparator` ([leanprover/comparator](https://github.com/leanprover/comparator)) checks, for every theorem in `config.json`, that
`ZBSolution` proves exactly the statement of `ZBChallenge` (with the same definitions), with no axioms beyond `propext`, `Quot.sound`
and `Classical.choice`, and that the Lean kernel accepts the proof.

- `../ZBChallenge.lean`: **self-contained file with the main results**. It imports only Mathlib, contains a verbatim copy of
  `ZeroSetsBidisk/Defs.lean`, and states the theorems with `sorry`. Generated; do not edit.
- `statements.lean`: the statements, copied from the project by `scripts/extract_statements.py`.
- `../ZBSolution.lean`: imports the project.
- `last_run.log`: log of the last run.

```sh
python3 scripts/extract_statements.py && python3 scripts/make_challenge.py
COMPARATOR_BWRAP=$PWD/scripts/bwrap-pkgs lake comparator --config comparator/config.json
```
`scripts/bwrap-pkgs` is needed only when `.lake/packages` is a symlink to a shared package directory.

**Result (2026-12-22, final tree): all 14 theorems accepted**; `last_run.log` ends with `Lean default kernel accepts the solution` and
`Your solution is okay!`.
