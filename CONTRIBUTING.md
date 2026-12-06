# Contributing

This repository holds one proof development and two Palomar records that are
checked against it:

- `RKBound/` is the proof development (library `RKBound`).
- `Palomar/Butcher/` is the record for Butcher's stage barriers.
- `Palomar/OrderNine/` is the record for the bound `s ≥ p + 4` for `p ≥ 9`.

Each record directory contains:

- `Challenge.lean`: the audited public statement. It imports only Mathlib,
  defines every object used in its theorem, and states the theorem with one
  deliberate `sorry`.
- `Solution.lean`: the same definitions, repeated word for word, and the
  proof. It does not import the Challenge.
- `comparator.json`: the configuration with which `lake comparator` judges the
  Solution against the Challenge.
- `formalization.yaml`: the record's public metadata (formalization.yaml v0.4).

`Palomar/Butcher/DefinitionChecks.lean` holds proved examples that test the
Challenge definitions on small cases.

## Rules for changes

1. Do not change a `Challenge.lean` without a new mathematical audit of the
   statement by a responsible maintainer. A change to a definition must be
   made identically in the Challenge and in the Solution of that record;
   Comparator rejects any difference.
2. Keep `definition_names` empty in both Comparator configurations. That field
   lists definition holes, and every definition here has a concrete body.
   Comparator compares the definitions used by the theorem automatically.
3. Introduce no axioms and no `sorry` outside the two Challenge theorems. The
   permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.
4. Keep the Lean and Mathlib pins (`lean-toolchain`, `lake-manifest.json`) and
   the documentation pins (`docbuild/lean-toolchain`,
   `docbuild/lake-manifest.json`) on the same Lean version. After changing a
   dependency, run `lake update` and
   `(cd docbuild && MATHLIB_NO_CACHE_ON_UPDATE=1 lake update)`, and commit both
   manifest files.
5. Keep each `formalization.yaml` accurate when the record changes, and keep
   `project.license` equal to `Apache-2.0`, matching `LICENSE`.

## Checks to run before committing

From the repository root:

```text
python3 scripts/check-lean-sources.py
ruby test/validate_formalization_test.rb
ruby scripts/validate-formalization.rb Palomar/Butcher/formalization.yaml Palomar/OrderNine/formalization.yaml
lake exe cache get
lake build
./scripts/verify-comparator.sh Palomar/Butcher/comparator.json
./scripts/verify-comparator.sh Palomar/OrderNine/comparator.json
(cd docbuild && DISABLE_EQUATIONS=1 lake build RKBound:docs)
```

`lake build` builds the proof development and both records.
`verify-comparator.sh` takes the configuration of one record and has no
default; it needs Linux with `bwrap` (bubblewrap). CI runs the same checks
except the documentation build, with one Comparator job for each record. The
documentation build is run by hand; besides the Lean sources it generates the
documentation of Mathlib, which takes a large amount of memory and time.

## Module system and file sizes

Every regular `.lean` source file in the submitted repository must use Lean's
module system and contain at most **10,000 physical lines**. This includes
every Challenge and Solution, unused source files, generated certificates,
contained projects, and local path dependencies. Ordinary comments may precede the
`module` header; module documentation belongs after it. Blank and comment lines
count. LF and CRLF each delimit one line; an unterminated final line counts,
and a final newline does not add an empty line.

Lake configuration files named `lakefile.lean` are exempt from the module
header requirement, but still have the 10,000-line cap. Files below `.git` or
`.lake` are excluded; submitted `.lean` symbolic links are rejected so a link
cannot hide an oversized source file. Separately declared
substantive source repositories for thin wrappers receive the same checks.
External pinned Git dependencies are outside this per-file limit; Lean still
checks their compatibility with the module system. The existing Challenge
limits of **1,000 lines and 100 KiB** also apply.

Porting requires more than adding `module`: make the declarations needed by
other modules public, use `public import` where the public interface needs an
import, and expose definitions whose bodies clients need. See
[Lean's modules and visibility reference](https://lean-lang.org/doc/reference/latest/Source-Files-and-Modules/#modules-and-visibility).
Rebuild and rerun Comparator after porting. Split oversized files into smaller
modules or reduce generated certificates; do not hide them in excluded paths.

The submission form and HTTPS intake check a bounded subset of the submitted
repository at the exact commit and report incomplete scans explicitly. They do
not scan separately declared substantive repositories; preparation checks those. The verifier scans the complete
checkout before builds and confirms headers with Lean's parser before running
submitted Lake code. Violations identify the file and require a corrected new
commit. These rules apply to new ordinary submissions and revisions; metadata
corrections retain their registered source and are not retroactively rejected.

Run `python3 scripts/check-lean-sources.py` before `lake build`. CI repeats this
non-executing check before installing dependencies or building. This local
check complements the full Palomar reusable workflow.
