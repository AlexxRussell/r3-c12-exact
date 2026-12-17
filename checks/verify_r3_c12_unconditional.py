#!/usr/bin/env python3
"""Portable unconditional finite verifier for R_3(C_12) = 24.

Replays all 17 bundled Python 3 standard-library verifier scripts in normal,
-O, and -OO modes (51 subprocess invocations; 34 RuntimeError guard checks),
and reconciles the exact 18-category deduplicated profile ledger
(4,470 - 281 = 4,189 distinct charged profiles < 5,000).
"""
if not __debug__:
    raise RuntimeError("Run without -O / -OO so assertions remain enabled.")

import ast
from contextlib import redirect_stdout
import importlib.util
from io import StringIO
from itertools import combinations
import os
from pathlib import Path
import re
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent

SCRIPTS = [
    "verify_c12_master.py",
    "verify_c12_dense_hosts.py",
    "verify_c12_c3.py",
    "verify_c12_eight_row.py",
    "verify_aug_c12.py",
    "verify_rooted_16.py",
    "verify_t874_short14.py",
    "verify_aug_c12_ties.py",
    "verify_c12_long_guarded.py",
    "verify_14_82.py",
    "verify_t774.py",
    "verify_aug_c12_complete.py",
    "verify_c12_repairs.py",
    "verify_f117.py",
    "verify_t874.py",
    "verify_t874_short14_gold.py",
    "verify_aug_c12_ties_gold.py",
]


def run_script(path: Path) -> list[str]:
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
    normal_lines: list[str] = []
    for flags in ([], ["-O"], ["-OO"]):
        proc = subprocess.run(
            [sys.executable, "-B", *flags, str(path)],
            env=env,
            cwd=str(HERE),
            capture_output=True,
            text=True,
        )
        assert proc.returncode == int(bool(flags)), (
            f"Unexpected return code {proc.returncode} for {path.name} {flags}: {proc.stderr}"
        )
        if flags:
            err_lines = proc.stderr.splitlines()
            assert err_lines and err_lines[-1].startswith("RuntimeError: ") and "Traceback (" in proc.stderr, (
                f"Expected RuntimeError traceback for {path.name} {flags}: {proc.stderr}"
            )
        else:
            normal_lines = proc.stdout.splitlines()
            if path.name == "verify_c12_long_guarded.py":
                caps = ast.literal_eval(
                    next(line[7:] for line in normal_lines if line.startswith("bounds "))
                )
                assert caps == [39, 44, 49, 54, 63, 70, 76, 81, 85, 88, 90, 91]
                stats = ast.literal_eval(
                    next(line for line in normal_lines if line.startswith("{"))
                )
                assert stats["clique calls"] == 741
                assert [stats[k] for k in ("cycles", "canonical", "ears", "residual")] == [12, 16, 56, 533]
    return normal_lines


def load_module(label: str):
    path = HERE / f"verify_{label}.py"
    spec = importlib.util.spec_from_file_location(label, path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def capture_bounds(mod):
    keys = set()
    bound = mod.bound

    def observed(m, p, d, marked=None):
        key = (m, p, d, marked)
        assert key not in keys
        keys.add(key)
        return bound(*key)

    mod.bound = observed
    return keys


def audit_earlier():
    dense, fallback = load_module("c12_dense_hosts"), load_module("t774")
    a = capture_bounds(dense)
    b = capture_bounds(fallback.dense)
    dense.short()
    dense.long()
    fallback.sums()
    fallback.odd()
    fallback.ports()
    assert (len(a), len(b), len(a & b)) == (102, 148, 61)
    assert dense.stats["port sums"] == 189
    assert len(a | b) == 189
    marks = set()
    for m in (13, 15, 17):
        for k in (3, 4, 5):
            for S in fallback.masks(m, k, range(m)):
                if min(tuple(sorted((i - j) * d % m for i in S)) for j in S for d in (-1, 1)) == S:
                    marks.add((m, 1, S[1], S))
    assert len(marks) == fallback.counts["canonical marks"] == 24 and marks <= b
    labelled = {(13, 1, S[1], S) for S in fallback.masks(13, 4, range(13))}
    assert len(labelled) == 52 and len(labelled & (a | b)) == 16
    U = (0, 2, 4, 6, 8)
    shifts = {
        (13, tuple(sorted((x + j) % 13 for x in U)))
        for j in range(1, 13)
        if all((x + d * j) % 13 not in {1, 3, 5, 7} for d in (-1, 1) for x in U)
    }
    seconds = {
        (m, S)
        for m in (13, 15)
        for k in range(2, 6)
        for S in fallback.masks(m, k, list(U) + list(range(9, m)))
        if max(S) > 8
    }
    assert len(shifts) == dense.stats["shift intersections"] == 4 and shifts <= seconds
    assert len(seconds) == fallback.counts["second marks"] == 150
    assert fallback.counts["port profiles"] == 160
    assert fallback.counts["extremal cliques"] == 6
    assert fallback.counts["clique mask comparisons"] == 312
    assert fallback.counts["ear sums"] == 79
    merged = a | b | labelled | marks
    assert len(merged) == 225
    repeat = load_module("t874")
    inputs = capture_bounds(repeat)
    repeat.sums()
    assert len(inputs) == 176 and inputs <= merged
    return merged


def audit_long_overlap(earlier_keys, outputs: dict[str, list[str]]) -> int:
    long = load_module("c12_long_guarded")
    cycles = {(m, 0, 0, None) for m in range(13, 25)}
    ears = {(14, p, d, None) for p in range(3, 11) for d in range(1, 8)}
    masks = set()
    for m in (13, 14):
        F = long.skeleton(m)
        offsets = {b - 2 for b in range(12, m, 2)}
        if m % 2:
            offsets.add(1)
        B = [((1 << m) - 1) ^ (1 << i) ^ x for i, x in enumerate(long.paths(F, offsets))]
        for L in long.masks(B, (1 << m) - 1):
            if len(L) not in ((4, 5) if m == 13 else (5, 6)):
                continue
            if min(tuple(sorted(d * (i - j) % m for i in L)) for j in L for d in (-1, 1)) == L:
                masks.add((m, 1, L[1], L))
    groups = [cycles, masks, ears]
    assert [len(group) for group in groups] == [12, 16, 56]
    assert [len(group & earlier_keys) for group in groups] == [8, 16, 28]
    stats = ast.literal_eval(outputs["verify_c12_long_guarded.py"][-2])
    assert stats["residual"] == 533
    return len((cycles | masks | ears) - earlier_keys) + stats["residual"]


def audit_master() -> tuple[int, int]:
    m, row = load_module("c12_master"), load_module("c12_eight_row")
    centres = {p for p in m.parts(23) if len(p) == 3}
    patterns = set(m.linear_patterns())
    base = {(p, r) for _, _, s, p, r in patterns if s >= 14 and p and p[0] == 8}
    roots = {(p, r) for p in ((8, 2), (8, 1, 1), (8, 1), (8,)) for r in row.roots(p)}
    assert base == roots and len(roots) == 10
    m.stats.clear()
    m.detail = True
    detail = StringIO()
    with redirect_stdout(detail):
        m.main()
    placements = [line for line in detail.getvalue().splitlines() if re.match(r"large [0-9]", line)]
    assert len(set(placements)) == len(placements) == 277
    assert (len(centres), len(patterns)) == (8, 190)
    boundary = set()
    for line in placements:
        parts = re.fullmatch(r"large (17|24) (\(7,\)|\(\)) (K8|\(.*?\)) (\(.*?\))", line)
        if not parts:
            continue
        order, sizes, shape, names = parts.groups()
        order = int(order)
        assert ast.literal_eval(sizes) == ((7,) if order == 17 else ())
        tag = {"K8": "K", "(2, 2)": "P", "()": 0}.get(shape)
        if tag is None:
            (tag,) = ast.literal_eval(shape)
        boundary.add((order, tag, ast.literal_eval(names)))
    rooted = {(17, t, (i,)) for t in (0, 2, 3, "K") for i in range(17)}
    unrooted = {(24, t, ()) for t in (0, 2, 3, 4, 5, "K", "P")}
    assert len(boundary & rooted) == 12 and len(boundary & unrooted) == 7
    assert boundary <= rooted | unrooted
    return len(centres) + len(patterns) + len(placements), 16 + len((rooted | unrooted) - boundary) + 3


def audit_gaps(outputs: dict[str, list[str]]) -> None:
    c3, aug = set(), set()
    for holes in combinations(range(25), 3):
        missing = {divmod(i, 5) for i in holes}
        cols = tuple(tuple(r for r in range(5) if (r, j) in missing) for j in range(5))
        if cols == tuple(sorted(cols)):
            c3.add(tuple(sorted(31 - sum(1 << r for r in col) for col in cols)))
        aug.add(tuple(sorted(31 - sum(1 << j for r, j in missing if r == i) for i in range(5))))
    assert c3 == aug and len(c3) == 95
    assert outputs["verify_c12_c3.py"][-1].endswith("(95, 15)")
    assert outputs["verify_c12_c3.py"][-2].endswith("(12, 179)")
    assert outputs["verify_aug_c12.py"][-1].endswith("117")
    assert outputs["verify_aug_c12.py"][1].endswith("21 profiles")


def audit_ties() -> tuple[int, int]:
    legacy = load_module("aug_c12_complete")
    recent = load_module("aug_c12_ties")
    old = {legacy.both_key(r) for r, _ in legacy.sparse_trials((), 127, (), 0, [0] * 6)}
    fam = [()]
    for size in (1, 5, 12, 51, 144, 236):
        fam = recent.extend(fam)
        assert len(fam) == size
    new = {legacy.both_key(r) for r in fam}
    assert (len(old), len(new), len(old & new), len(old | new)) == (735, 236, 61, 910)
    return len(new), len(old - new)


def audit_ledger(outputs: dict[str, list[str]]):
    with redirect_stdout(StringIO()):
        total_master, root_extra = audit_master()
        earlier_keys = audit_earlier()
        added_long = audit_long_overlap(earlier_keys, outputs)
        audit_gaps(outputs)
        replacement, old_only = audit_ties()

    assert outputs["verify_c12_eight_row.py"][-2:] == ["6 233", "7 875"]
    split = ast.literal_eval(outputs["verify_f117.py"][-2])
    split_total = 17 + sum(
        split[k] for k in ("cycle sums", "clique columns", "port rows", "core sizes", "eight-core shortages")
    )
    trip = ast.literal_eval(outputs["verify_t874.py"][-2].split("} {")[0] + "}")
    assert trip["port eliminations"] == 71
    totals = sum(1 for x in range(11) for y in range(x + 1) if 0 <= 10 - x - y <= y)
    trip_total = (
        trip["path list comparisons"]
        + totals
        + trip["ten profiles"]
        + trip["short rows"]
        + 8 * 3
        + 8
        + 18
    )
    assert outputs["verify_c12_repairs.py"][-1].endswith("12 ordinary types + 9 path shapes + 2 Y types = 23.")
    original, gold = outputs["verify_t874_short14.py"], outputs["verify_t874_short14_gold.py"]
    assert original[0] == gold[0] and original[1:-1] == gold[2:-1]
    assert gold[1] == "Star regression: drop 6 leaves 5 edges, trim 7 leaves 4 crossings"
    assert gold[-2] == "NEW_PROFILES = 13"

    categories = (
        total_master,
        189,
        95 + 15 + 12,
        233 + 875,
        len(earlier_keys),
        150,
        160,
        6,
        312,
        79,
        21 + 1,
        root_extra,
        split_total,
        trip_total,
        12 + 9 + 2,
        13,
        replacement,
        added_long,
    )
    assert categories == (475, 189, 122, 1108, 225, 150, 160, 6, 312, 79, 22, 75, 114, 315, 23, 13, 236, 565)
    gross = 4956 - 735 + replacement + 13
    deductions = (61, 24, 16, 4, 95, 10, 19, 52)
    assert gross == 4470 and sum(deductions) == 281 and gross - sum(deductions) == sum(categories) == 4189
    both = sum(categories) + old_only
    assert (both, both + 22) == (4863, 4885)
    return categories, deductions, sum(categories), both, both + 22


def main() -> int:
    t0 = time.perf_counter()
    outputs: dict[str, list[str]] = {}
    for name in SCRIPTS:
        path = HERE / name
        assert path.is_file(), f"Missing bundled verifier: {path}"
        outputs[name] = run_script(path)
    assert len(outputs) == 17

    categories, deductions, distinct_total, with_legacy, with_discarded = audit_ledger(outputs)
    assert distinct_total == 4189 < 5000
    assert with_legacy == 4863 < 5000
    assert with_discarded == 4885 < 5000

    elapsed = time.perf_counter() - t0
    print(
        f"UNCONDITIONAL R3(C12)=24 VERIFIER PASS: "
        f"scripts={len(SCRIPTS)} (normal_pass={len(SCRIPTS)}, opt_runtime_errors={2 * len(SCRIPTS)}), "
        f"distinct_profiles={distinct_total} (<5000; both_sets={with_legacy}, "
        f"incl_discarded={with_discarded}), "
        f"elapsed={elapsed:.4f}s"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
