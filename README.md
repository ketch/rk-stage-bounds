# Stage lower bounds for explicit Runge–Kutta methods, verified in Lean

This repository contains machine-checked proofs of two lower bounds on the number of stages `s`
of an explicit Runge–Kutta method. Both hold for tableaux with coefficients in an arbitrary field
`K` of characteristic zero, and both assume only the order conditions of *rooted caterpillars*:
rooted trees in which every vertex has at most one child that is not a leaf. These are the order
conditions for linear non-autonomous problems `y' = M(t) y`, and every method of order `p`
satisfies them.

Throughout, `A` is a strictly lower-triangular `s × s` matrix over `K`, `b` is the weight vector,
the abscissas are `c = A e`, and the order condition of a rooted tree `T` is
`bᵀ Φ(T) = 1 / γ(T)`.

**Result 1: Butcher's stage barriers.** If the order conditions hold for every rooted caterpillar
with at most `p` vertices, then

1. `s > p + n` for every integer `n ≥ 0` with `p ≥ uₙ`, where `u₀ = 5` and
   `uₙ₊₁ = ⌊(4uₙ + 2n + 3)/3⌋` (Butcher, 1975);
2. `s ≥ p + 3` if `p ≥ 8` (Butcher, 1985).

In particular, orders 5, 6, 7 and 8 need at least 6, 7, 9 and 11 stages.

**Result 2: order nine and higher.** If `p ≥ 9` and the order conditions hold for every rooted
caterpillar with between 2 and `p` vertices, then `s ≥ p + 4`. The condition `bᵀ e = 1` is not
needed. For `p = 9` this gives the lower bound of thirteen stages. That thirteen stages suffice
for order nine is a separate result and is not proved here.

## Where to find each result

| | Result 1: Butcher's stage barriers | Result 2: `s ≥ p + 4` for `p ≥ 9` |
|---|---|---|
| Paper | D. I. Ketcheson, *The minimum number of stages for explicit Runge–Kutta methods applied to linear non-autonomous problems* (manuscript, 2026), Corollary 7 | D. I. Ketcheson, *A stage bound for explicit Runge–Kutta methods of order nine and higher* (manuscript, 2026), the stage lower bound in part (a) of the main theorem |
| Statement (Challenge) | [Palomar/Butcher/Challenge.lean](Palomar/Butcher/Challenge.lean) | [Palomar/OrderNine/Challenge.lean](Palomar/OrderNine/Challenge.lean) |
| Lean theorem | `ERKLowerBounds.caterpillar_stage_barriers` | `ERKOrderNine.caterpillar_stage_bound` |
| Proof (Solution) | [Palomar/Butcher/Solution.lean](Palomar/Butcher/Solution.lean) | [Palomar/OrderNine/Solution.lean](Palomar/OrderNine/Solution.lean) |
| Comparator config | [Palomar/Butcher/comparator.json](Palomar/Butcher/comparator.json) | [Palomar/OrderNine/comparator.json](Palomar/OrderNine/comparator.json) |
| Metadata | [Palomar/Butcher/formalization.yaml](Palomar/Butcher/formalization.yaml) | [Palomar/OrderNine/formalization.yaml](Palomar/OrderNine/formalization.yaml) |

## Reading the statements

Each Challenge file is self-contained: it imports only Mathlib, defines every object that appears
in its theorem (rooted trees, order, density, elementary weights, rooted caterpillars, strict lower
triangularity and the order hypothesis), and states the theorem with `sorry` in place of the
proof. To audit what has been proved, it is enough to read that one file.

Each Solution file repeats the same definitions, proves the same theorem, and does not import the
Challenge. The tool `lake comparator` checks that the two files state the same theorem with the
same definitions, that the proof uses no axioms other than `propext`, `Quot.sound` and
`Classical.choice`, and that the proof is accepted by Lean's kernel and by two independent
kernels (nanoda and con-ron).

Small checks of the definitions (for example `u₀, …, u₃ = 5, 7, 11, 17`, and that `[[τ],[τ]]` is
not a rooted caterpillar) are in
[Palomar/Butcher/DefinitionChecks.lean](Palomar/Butcher/DefinitionChecks.lean).

## What is and is not formalized

- Formalized: the two algebraic statements above. The proof development in [RKBound/](RKBound)
  contains Lean proofs of Butcher's 1975 and 1985 arguments, with the corrections to the published
  proofs that are described in the first paper, and of the order-nine argument of the second
  paper. The entry points are [RKBound/Release.lean](RKBound/Release.lean) (Result 1) and
  [RKBound/Final.lean](RKBound/Final.lean) (Result 2).
- Not formalized: the equivalence between the rooted caterpillar conditions and order of accuracy
  on linear non-autonomous differential equations, the single skew-symmetric test problem of the
  first paper, and the existence of methods that attain the bounds. These are proved or cited in
  the papers.
- The proof of Result 2 goes through stronger statements about weighted caterpillar systems
  (weights `(1-t)ⁿ/n!`). These are internal to the proof development; the public theorem is the
  unweighted case stated with rooted trees.

## Building and checking

Pinned versions: Lean `v4.36.0` ([lean-toolchain](lean-toolchain)) and Mathlib `v4.36.0`, commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` ([lake-manifest.json](lake-manifest.json)).

A clean build, from the repository root:

```text
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
```

`lake build` builds the proof development, both Challenges and both Solutions. The only `sorry`
warnings it reports are the deliberate ones in the Challenge files. To build one record alone, use
`lake build ButcherChallenge ButcherSolution` or `lake build OrderNineChallenge OrderNineSolution`.

The Comparator checks, one for each result:

```text
./scripts/verify-comparator.sh Palomar/Butcher/comparator.json
./scripts/verify-comparator.sh Palomar/OrderNine/comparator.json
```

These need Linux with `bwrap` (bubblewrap), which `lake comparator` uses to sandbox the build it
judges. Each command exited with status 0 when it was run on the sources of its record as committed
here, with Lean's kernel, nanoda and con-ron accepting the Solution.

## AI assistance and human review

Three AI models assisted with this work:

- Claude Opus 5.5 (Anthropic) and GPT-6.2 Astra (OpenAI, through ChatGPT) assisted in developing
  the mathematics and in writing and editing the two papers.
- Claude Opus 5.5 wrote the Lean proof development in [RKBound/](RKBound).
- Claude Fable 5.2 (Anthropic) prepared this repository: the migration to Lean's module system,
  the Challenge and Solution files, the Comparator configurations, the metadata and this README.

David I. Ketcheson audited both Challenge files, that is, the two public statements and the
definitions they use, against the papers. That audit concerns the statements only. The proofs
are verified by machine, as described above; no independent human review of the Lean proofs is
claimed.

## Other files

The root files `Challenge.lean`, `Solution.lean`, `comparator.json` and `formalization.yaml`, and
the directories `PalomarTemplate/` and `docbuild/`, are unmodified parts of the
[Palomar](https://palomar-registry.org/) project template from which this repository was started.
They are not part of either result. The two records are prepared for the Palomar registry, whose
submission form is at <https://submit.palomar-registry.org/>.

## License

Apache License 2.0; see [LICENSE](LICENSE).
