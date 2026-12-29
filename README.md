# The three-colour Ramsey number of the twelve-cycle

Alexander J. D. Russell · [ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460) · [Paper](https://github.com/AlexxRussell/r3-c12-exact/blob/v1.0.0/paper/R3_C12_PAPER.pdf) · [Lean 4.33.1 release](https://github.com/AlexxRussell/r3-c12-exact/tree/v1.0.0)

Every colouring of the edges of $K_{24}$ with three colours has a monochromatic twelve-cycle. On $K_{23}$ one can avoid all such cycles. Thus $R_3(C_{12})=24$, the case $k=6$ of the conjecture $R_3(C_{2k})=4k$.

## The two statements

* `ThreeColourCycles.twelve_cycle_ramsey` gives the least order forcing the cycle. Its adjacency test includes both orientations and the edge from position 11 to position 0.
* `ThreeColourCycles.sharp_bounds` gives an avoiding colouring at order 23 and a cycle in every colouring at order 24. The injective map from `Fin 12` assigns distinct vertices to the twelve positions.

A colouring is a symmetric function to `Fin 3`. The diagonal is immaterial. Edges between nonconsecutive cycle vertices may have any colour.

## Proof structure

The [lower bound](CycleProofs/C1Lower.lean) uses four blocks of five vertices and three extra vertices. Removing one designated vertex in each colour leaves components of order at most ten in that colour. A twelve-cycle would leave a path on at least eleven vertices.

For the upper bound, the [block-cut reduction](CycleProofs/C12BlockTree.lean) and the host lemmas feed the [main assembly](CycleProofs/C12Main.lean). The [independent restatements](CycleProofs/RefereeAudit.lean) express both conclusions without any auxiliary graph definitions. Four long files are split at section boundaries, with the first sections in the corresponding `PartOne` modules. See the [third-party notices](THIRD_PARTY.md) for the upstream graph definitions.

## Verification

[Challenge.lean](Challenge.lean) states the results independently of the [proof library](CycleProofs.lean). [Solution.lean](Solution.lean) supplies the proofs and prints their axiom dependencies. Only the Challenge contains placeholders. The [comparator configuration](comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`.

With Elan, Git and bubblewrap on Linux, run the following commands at the repository root. The toolchain and manifest pin Lean and Mathlib to 4.37.1.

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

The [GitHub Actions workflow](.github/workflows/palomar.yml) runs Palomar's full mechanical preflight on pushes to `palomar`. [formalization.yaml](formalization.yaml) records provenance, scope, automated assistance and review. The [MIT licence](LICENSE) applies to my Lean code. The original paper retains its own licence.
