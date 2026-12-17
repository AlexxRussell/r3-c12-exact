# The Three-Colour Ramsey Number of the Twelve-Cycle: $R_3(C_{12}) = 24$

Alexander J. D. Russell · [ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460) · Version 1.0.0

[Read the paper](paper/R3_C12_PAPER.pdf) · [LaTeX source](paper/R3_C12_PAPER.tex) · [Citation metadata](ZENODO_METADATA.json)

**Author:** Alexander J. D. Russell ([ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460))
**Citation:** A. J. D. Russell
**Verification:** Unmodified stock Lean `4.33.1` + transitive `leanchecker --fresh` across all `53` source files / `189,957` lines using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `native_decide`, accompanied by a standalone 17-script Python 3 cross-check passing in under 10 seconds.

## Main Theorem

$$R_3(C_{12}) = 24.$$

This resolves the case $k = 6$ of Dzido's (2005) conjecture $R_3(C_{2k}) = 4k$ for all $k \ge 3$ (the three-colour even-cycle slice of Erdős Problem #555, Erdős and Graham 1975), immediately following the first open case $R_3(C_{10}) = 20$. The proof is completely elementary and regularity-free, uses no SAT/CDCL solvers and no million-node colouring searches, and isolates its finite cross-checks into `4,189` distinct indexed profiles (`4,470` gross minus `281` shared deductions; strictly below `5,000`) verified in under `10` seconds across `17` standalone Python 3 standard-library scripts. The complete theorem $R_3(C_{12}) = 24$ is machine-checked end-to-end in unmodified stock Lean `4.33.1` using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Archive Contents

* `paper/R3_C12_PAPER.{tex,pdf}`: Complete AMS-style monograph (12 sections + verified bibliography + Appendix A with Paper-to-Lean correspondence table across all 49 proof modules, equivalent formal routes, `decide +kernel` disclosure, and complete 53-file SHA-256 manifest; zero em dashes).
* `lean/src/` (`51` frozen `.lean` files, `189,767` lines, zero local project `.olean`s): `49` proof modules (`189,615` lines) + `AuditR3C12.lean` (`41` lines) + author-supplied zero-shadowing export check `RefereeAudit.lean` (`111` lines); combined with `2` pinned upstream library files (`EdgeColouring.lean`, `52` lines; `Ramsey.lean`, `138` lines), the formalization totals `53` files and `189,957` lines.
* `lean/lean-toolchain`, `lean/build.sh`, `lean/verify_c1.py`, `lean/SOURCES_SHA256.txt` (`53` entries): Reproducible zero-Lake build and `leanchecker --fresh` replay harness.
* `lean/gen/` (`3` scripts): Sanitized deterministic Lean certificate generators (`gen_c12_long.py`, `gen_c12_t874.py`, `gen_c12_ties.py`).
* `lean/KERNEL_AUDIT_RECEIPT.txt` and `lean/PP_ALL_TRANSCRIPT.txt`: Clean-room build/kernel timings (`806.60 s` compile, `975.07 s` `leanchecker`, `1,784.78 s` total including `2.04 s` harness overhead, `7.02 GB` peak RSS), `12/12` axiom reports strictly `[propext, Classical.choice, Quot.sound]`, and untruncated `pp.all` elaboration transcript (all `43` distinct constant symbols strictly in Lean core, Mathlib `v4.33.1`, or the two upstream `SimpleGraph` Ramsey definitions; `0` `C1.` hits).
* `checks/verify_r3_c12_unconditional.py` and `checks/verify_*.py` (`17` standalone scripts): Complete bundled Python 3 standard-library finite cross-check suite reproducing all `4,189` distinct indexed profiles in under `10` seconds (`51` subprocess runs across normal, `-O`, and `-OO` modes).
* `assemble_clean_lean_tarball.sh`, `ZENODO_METADATA.json`, `LICENSE-CODE.txt`.

## Reproducible Verification

Verify the 53-file source inventory, banned-token scan, import order, and 12 recorded axiom reports without compiling:

```sh
./lean/build.sh --sources-only
```

Rebuild all 53 modules from zero `.olean` files and run transitive `leanchecker --fresh` (requires stock Lean `4.33.1` commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and a prepared `formal-conjectures` checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Mathlib `v4.33.1`):

```sh
LEAN_BIN=/path/to/lean FORMAL_CONJECTURES_DIR=/path/to/formal-conjectures ./lean/build.sh --jobs 2
```

Run the standalone Python finite cross-check (standard library only, under 10 seconds):

```sh
python3 -B checks/verify_r3_c12_unconditional.py
```

Running the Python suite with assertions disabled (`python3 -B -O` or `-OO`) intentionally aborts immediately with `RuntimeError` so no check can be silently skipped.

## Licensing

Manuscript and explanatory text: CC-BY-4.0. Original Lean 4 and Python verification code: MIT (`LICENSE-CODE.txt`).
