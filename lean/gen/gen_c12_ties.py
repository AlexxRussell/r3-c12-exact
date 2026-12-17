#!/usr/bin/env python3
"""Deterministic witness generator & independent verifier for C12CertTies.lean.

Generates the depth-by-depth orbit transition & alternating C_12 witness tables
for Paper Section 11.4 §1 (the 236 supporting-triple tie orbits on 6 rows x 8 labels),
using zero in-kernel search:
- Depth 1: 1 orbit (mask 15)
- Depth 2: 5 orbits (5 extensions)
- Depth 3: 12 orbits (57 extensions: 8 core + 49 transitions)
- Depth 4: 51 orbits (278 extensions: 85 core + 193 transitions), sharded 3 x 17
- Depth 5: 144 orbits (1,779 extensions: 925 core + 854 transitions), sharded 6 x 24
- Depth 6: 6,403 extensions -> 4,159 non-target skipped + 939 core + 1,305 direct (red C12, blue C12) pairs
  (covering all 236 final orbits with both red and blue alternating C_12 witnesses).
"""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from pathlib import Path
import sys
import time

F4 = tuple(x for x in range(256) if x.bit_count() == 4)
assert len(F4) == 70


def pop8(m: int) -> int:
    return (
        (m & 1) + ((m >> 1) & 1) + ((m >> 2) & 1) + ((m >> 3) & 1)
        + ((m >> 4) & 1) + ((m >> 5) & 1) + ((m >> 6) & 1) + ((m >> 7) & 1)
    )


def has_bit(m: int, j: int) -> bool:
    return ((m >> j) & 1) == 1


def eq_mask(rows) -> int:
    eq = 127
    for r in rows:
        eq &= 127 - ((r ^ (r >> 1)) & 127)
    return eq


def sort_cols(rows):
    n = len(rows)
    cols = [sum(((r >> j) & 1) << i for i, r in enumerate(rows)) for j in range(8)]
    cols.sort()
    return tuple(sum(((cols[j] >> i) & 1) << j for j in range(8)) for i in range(n))


@lru_cache(None)
def perm_col_map(order):
    return tuple(
        sum(1 << i for i, j in enumerate(order) if (x >> j) & 1)
        for x in range(1 << len(order))
    )


def canonical_key(rows):
    n = len(rows)
    cols = tuple(sum(1 << i for i, r in enumerate(rows) if (r >> j) & 1) for j in range(8))

    def one(c):
        sig = [tuple(sorted(x.bit_count() for x in c if (x >> i) & 1)) for i in range(n)]
        groups = [tuple(i for i, v in enumerate(sig) if v == s) for s in sorted(set(sig))]
        return min(
            tuple(sorted(perm_col_map(sum(p, ()))[x] for x in c))
            for p in product(*(permutations(g) for g in groups))
        )

    return min(one(cols), one(tuple(x ^ ((1 << n) - 1) for x in cols)))


@lru_cache(None)
def find_core_t(a: int, b: int, c: int) -> int:
    for t in F4:
        x, y, z = t ^ a, t ^ b, t ^ c
        if (
            x.bit_count() <= 2
            and y.bit_count() <= 2
            and z.bit_count() <= 2
            and (x & y) == 0
            and (x & z) == 0
            and (y & z) == 0
        ):
            return t
    return -1


def find_core_ext(rows, a: int):
    d = len(rows)
    for i in range(d):
        for j in range(i + 1, d):
            t = find_core_t(rows[i], rows[j], a)
            if t != -1:
                return (i, j, t)
    return None


def is_target6(rows) -> bool:
    r0, r1, r2, r3, r4, r5 = rows
    rs = (r0, r1, r2, r3, r4, r5)
    n = (
        1
        + int(r1 != r0)
        + int(r2 != r0 and r2 != r1)
        + int(r3 != r0 and r3 != r1 and r3 != r2)
        + int(r4 != r0 and r4 != r1 and r4 != r2 and r4 != r3)
        + int(r5 != r0 and r5 != r1 and r5 != r2 and r5 != r3 and r5 != r4)
    )
    degs = [sum(int(pop8(x & y) == 3) for y in rs) for x in rs]
    c0 = sum(int(d == 0) for d in degs)
    c1 = sum(int(d == 1) for d in degs)
    c2 = sum(int(d == 2) for d in degs)
    return (
        n == 4
        or (n == 5 and c0 == 3 and c2 == 3)
        or (n == 6 and (c0 + c1 == 6 or (c0 == 1 and c1 == 2 and c2 == 3)))
    )


def perm_mask8(m: int, col_perm) -> int:
    out = 0
    for k, p in enumerate(col_perm):
        out |= ((m >> p) & 1) << k
    return out


def find_iso(src, dst):
    """Find (flip, row_perm, col_perm) such that for all k in range(d):
    perm_mask8(255 - src[row_perm[k]] if flip else src[row_perm[k]], col_perm) == dst[k].
    """
    d = len(src)
    assert len(dst) == d
    dst_cols = [sum(((dst[i] >> c) & 1) << i for i in range(d)) for c in range(8)]
    dst_col_counts = Counter(dst_cols)

    for flip in (0, 1):
        s_rows = tuple(255 - x if flip else x for x in src)
        for rp in permutations(range(d)):
            pr = tuple(s_rows[rp[k]] for k in range(d))
            src_cols = [sum(((pr[i] >> c) & 1) << i for i in range(d)) for c in range(8)]
            if Counter(src_cols) != dst_col_counts:
                continue
            buckets = {}
            for c, sig in enumerate(src_cols):
                buckets.setdefault(sig, []).append(c)
            cp = []
            for sig in dst_cols:
                cp.append(buckets[sig].pop())
            assert len(set(cp)) == 8
            for k in range(d):
                assert perm_mask8(pr[k], cp) == dst[k]
            return flip, rp, tuple(cp)
    raise AssertionError(f"No isomorphism between {src} and {dst}")


def pack_octal(digits) -> int:
    v = 0
    for i, d in enumerate(digits):
        assert 0 <= d < 8
        v |= d << (3 * i)
    return v


def pack_map_wit(oid: int, flip: int, rp, cp) -> int:
    c_pack = pack_octal(cp)
    r_pack = pack_octal(rp)
    return 16384 + (c_pack | (r_pack << 24) | (flip << 39) | (oid << 40))


def pack_core_wit(i: int, j: int, t: int) -> int:
    assert 0 <= i < j < 5 and 0 <= t < 256
    code = t + 256 * (i + 8 * j)
    assert code < 16384
    return code


def find_cyc12(rows, is_blue: bool) -> int:
    """Find alternating C_12 witness (u1..u5, y0..y5) fixing u0 = 0."""
    rs = tuple(255 - x if is_blue else x for x in rows)

    def dfs(curr, rem, free, u_acc, y_acc):
        if not rem:
            close = rs[curr] & rs[0] & free
            if close:
                y5 = (close & -close).bit_length() - 1
                return u_acc, y_acc + [y5]
            return None
        for nxt in rem:
            labels = rs[curr] & rs[nxt] & free
            while labels:
                pick = labels & -labels
                y = pick.bit_length() - 1
                res = dfs(nxt, [x for x in rem if x != nxt], free ^ pick, u_acc + [nxt], y_acc + [y])
                if res is not None:
                    return res
                labels ^= pick
        return None

    res = dfs(0, [1, 2, 3, 4, 5], 255, [], [])
    assert res is not None, f"No C12 for rows={rows}, is_blue={is_blue}"
    us, ys = res
    assert len(us) == 5 and len(ys) == 6
    assert sorted(us) == [1, 2, 3, 4, 5]
    assert len(set(ys)) == 6
    seq = [0] + us
    for idx in range(6):
        a = seq[idx]
        b = seq[(idx + 1) % 6]
        assert has_bit(rs[a], ys[idx]) and has_bit(rs[b], ys[idx])
    return pack_octal(us) | (pack_octal(ys) << 15)


# ===========================================================================
# Exact mirror of Lean kernel checker (independent replay validation)
# ===========================================================================

def check_core_lean(rows, a: int, code: int) -> bool:
    d = len(rows)
    t = code & 255
    q = code >> 8
    i = q & 7
    j = q >> 3
    if not (t < 256 and pop8(t) == 4 and i < j and j < d):
        return False
    x = t ^ rows[i]
    y = t ^ rows[j]
    z = t ^ a
    return (
        pop8(x) <= 2 and pop8(y) <= 2 and pop8(z) <= 2
        and (x & y) == 0 and (x & z) == 0 and (y & z) == 0
    )


def check_iso_lean(src, dst_table, code: int) -> bool:
    d = len(src)
    v = code - 16384
    c_pack = v & 0xFFFFFF
    v1 = v >> 24
    r_pack = v1 & 0x7FFF
    v2 = v1 >> 15
    flip = (v2 & 1) == 1
    oid = v2 >> 1
    if oid >= len(dst_table):
        return False
    dst = dst_table[oid]
    cp = [(c_pack >> (3 * k)) & 7 for k in range(8)]
    cmask = 0
    for p in cp:
        cmask |= 1 << p
    if cmask != 255:
        return False
    rp = [(r_pack >> (3 * k)) & 7 for k in range(d)]
    if any(q >= d for q in rp):
        return False
    rmask = 0
    for q in rp:
        rmask |= 1 << q
    if rmask != (1 << d) - 1:
        return False
    for k in range(d):
        r = src[rp[k]]
        if flip:
            r = 255 - r
        if perm_mask8(r, cp) != dst[k]:
            return False
    return True


def check_cyc12_lean(rows, is_blue: bool, w: int) -> bool:
    us = [(w >> (3 * k)) & 7 for k in range(5)]
    ys = [(w >> (15 + 3 * k)) & 7 for k in range(6)]
    if any(u < 1 or u > 5 for u in us):
        return False
    cmask_u = 0
    for u in us:
        cmask_u |= 1 << u
    if cmask_u != 62:
        return False
    cmask_y = 0
    for y in ys:
        cmask_y |= 1 << y
    if pop8(cmask_y) != 6:
        return False
    rs = tuple(255 - x if is_blue else x for x in rows)
    seq = [0] + us
    for k in range(6):
        a = seq[k]
        b = seq[(k + 1) % 6]
        if not (has_bit(rs[a], ys[k]) and has_bit(rs[b], ys[k])):
            return False
    return True


def build_all():
    t0 = time.monotonic()
    orbs = {1: [(15,)]}
    steps = {}
    step5_chunks = []

    for depth in range(2, 6):
        prev = orbs[depth - 1]
        dest_key_to_oid = {}
        dest_list = []
        for rows in prev:
            eq = eq_mask(rows)
            for a in F4:
                if eq & (a >> 1) & (255 - a):
                    continue
                if find_core_ext(rows, a) is not None:
                    continue
                v = rows + (a,)
                k = canonical_key(v)
                if k not in dest_key_to_oid:
                    dest_key_to_oid[k] = len(dest_list)
                    dest_list.append(sort_cols(v))
        orbs[depth] = dest_list

        def emit_chunk(chunk_rows):
            stream = []
            c_core = c_map = 0
            for rows in chunk_rows:
                eq = eq_mask(rows)
                for a in F4:
                    if eq & (a >> 1) & (255 - a):
                        continue
                    hit = find_core_ext(rows, a)
                    if hit is not None:
                        code = pack_core_wit(*hit)
                        assert check_core_lean(rows, a, code)
                        stream.append(code)
                        c_core += 1
                    else:
                        v = rows + (a,)
                        oid = dest_key_to_oid[canonical_key(v)]
                        flip, rp, cp = find_iso(v, dest_list[oid])
                        code = pack_map_wit(oid, flip, rp, cp)
                        assert check_iso_lean(v, dest_list, code)
                        stream.append(code)
                        c_map += 1
            return stream, c_core, c_map

        if depth == 5:
            tot_core = tot_map = 0
            for ch in range(3):
                st, cc, cm = emit_chunk(prev[ch * 17 : (ch + 1) * 17])
                step5_chunks.append(st)
                tot_core += cc
                tot_map += cm
            print(f"depth 5: {len(dest_list)} orbits, {sum(len(s) for s in step5_chunks)} wits ({tot_core} core, {tot_map} map, 3 chunks)")
        else:
            st, cc, cm = emit_chunk(prev)
            steps[depth] = st
            print(f"depth {depth}: {len(dest_list)} orbits, {len(st)} wits ({cc} core, {cm} map)")

    assert [len(orbs[d]) for d in (1, 2, 3, 4, 5)] == [1, 5, 12, 51, 144]

    # Depth 5 -> 6 (sharded into 6 chunks of 24 depth-5 orbits each)
    orbs5 = orbs[5]
    step6_chunks = []
    tot_skip = tot_core = tot_cyc = 0
    final_keys = set()
    for ch in range(6):
        chunk_orbs = orbs5[ch * 24 : (ch + 1) * 24]
        stream = []
        for rows in chunk_orbs:
            eq = eq_mask(rows)
            for a in F4:
                if eq & (a >> 1) & (255 - a):
                    continue
                v = rows + (a,)
                if not is_target6(v):
                    tot_skip += 1
                    continue
                hit = find_core_ext(rows, a)
                if hit is not None:
                    code = pack_core_wit(*hit)
                    assert check_core_lean(rows, a, code)
                    stream.append(code)
                    tot_core += 1
                else:
                    final_keys.add(canonical_key(v))
                    rc = find_cyc12(v, False)
                    bc = find_cyc12(v, True)
                    assert check_cyc12_lean(v, False, rc)
                    assert check_cyc12_lean(v, True, bc)
                    stream.append(16384 + rc)
                    stream.append(bc)
                    tot_cyc += 1
        step6_chunks.append(stream)

    assert len(final_keys) == 236
    assert (tot_skip, tot_core, tot_cyc) == (4159, 939, 1305)
    print(
        f"depth 6: 236 final orbits, {tot_skip} non-target skipped, "
        f"{tot_core} core, {tot_cyc} red+blue C12 pairs "
        f"(total stream ints = {sum(len(c) for c in step6_chunks)}, {time.monotonic()-t0:.2f}s)"
    )

    # Independent replay verification of ALL streams
    for depth in range(2, 5):
        idx = 0
        st = steps[depth]
        for rows in orbs[depth - 1]:
            eq = eq_mask(rows)
            for a in F4:
                if eq & (a >> 1) & (255 - a):
                    continue
                code = st[idx]
                idx += 1
                if code < 16384:
                    assert check_core_lean(rows, a, code)
                else:
                    assert check_iso_lean(rows + (a,), orbs[depth], code)
        assert idx == len(st)

    for ch in range(3):
        idx = 0
        st = step5_chunks[ch]
        for rows in orbs[4][ch * 17 : (ch + 1) * 17]:
            eq = eq_mask(rows)
            for a in F4:
                if eq & (a >> 1) & (255 - a):
                    continue
                code = st[idx]
                idx += 1
                if code < 16384:
                    assert check_core_lean(rows, a, code)
                else:
                    assert check_iso_lean(rows + (a,), orbs[5], code)
        assert idx == len(st)

    for ch in range(6):
        idx = 0
        st = step6_chunks[ch]
        for rows in orbs5[ch * 24 : (ch + 1) * 24]:
            eq = eq_mask(rows)
            for a in F4:
                if eq & (a >> 1) & (255 - a):
                    continue
                v = rows + (a,)
                if not is_target6(v):
                    continue
                code = st[idx]
                idx += 1
                if code < 16384:
                    assert check_core_lean(rows, a, code)
                else:
                    rc = code - 16384
                    bc = st[idx]
                    idx += 1
                    assert check_cyc12_lean(v, False, rc)
                    assert check_cyc12_lean(v, True, bc)
        assert idx == len(st)

    print("Independent Lean-mirror replay verification: 100% PASSED")
    return orbs, steps, step5_chunks, step6_chunks


def build_bst(items, fmt_val, lo, hi) -> str:
    if hi - lo == 1:
        return fmt_val(items[lo])
    mid = (lo + hi) // 2
    left = build_bst(items, fmt_val, lo, mid)
    right = build_bst(items, fmt_val, mid, hi)
    return f"(if i < {mid} then {left} else {right})"


def fmt_nat_list(name: str, vals, per_line: int = 12, private: bool = True) -> str:
    vis = "private " if private else ""
    lines = [f"{vis}def {name} : List Nat := ["]
    for i in range(0, len(vals), per_line):
        chunk = ", ".join(str(x) for x in vals[i : i + per_line])
        comma = "," if i + per_line < len(vals) else ""
        lines.append(f"  {chunk}{comma}")
    lines.append("]")
    return "\n".join(lines)


def fmt_tuple_list(name: str, items, ty: str, private: bool = True) -> str:
    vis = "private " if private else ""
    lines = [f"{vis}def {name} : List ({ty}) := ["]
    per_line = 6 if len(items[0]) <= 3 else 4
    for i in range(0, len(items), per_line):
        chunk = ", ".join("(" + ", ".join(str(x) for x in t) + ")" for t in items[i : i + per_line])
        comma = "," if i + per_line < len(items) else ""
        lines.append(f"  {chunk}{comma}")
    lines.append("]")
    return "\n".join(lines)


def emit_data_block(orbs, steps, step5_chunks, step6_chunks, private: bool = True) -> str:
    vis = "private " if private else ""
    parts = []
    parts.append(fmt_nat_list("masks4", list(F4), per_line=18, private=private))
    parts.append(fmt_tuple_list("orbs2List", orbs[2], "Nat × Nat", private=private))
    parts.append(fmt_tuple_list("orbs3List", orbs[3], "Nat × Nat × Nat", private=private))
    for ch in range(3):
        parts.append(
            fmt_tuple_list(
                f"orbs4List{ch}",
                orbs[4][ch * 17 : (ch + 1) * 17],
                "Nat × Nat × Nat × Nat",
                private=private,
            )
        )
    for ch in range(6):
        parts.append(
            fmt_tuple_list(
                f"orbs5List{ch}",
                orbs[5][ch * 24 : (ch + 1) * 24],
                "Nat × Nat × Nat × Nat × Nat",
                private=private,
            )
        )

    for d, ty in (
        (2, "Nat × Nat"),
        (3, "Nat × Nat × Nat"),
        (4, "Nat × Nat × Nat × Nat"),
        (5, "Nat × Nat × Nat × Nat × Nat"),
    ):
        bst = build_bst(orbs[d], lambda t: "(" + ", ".join(str(x) for x in t) + ")", 0, len(orbs[d]))
        parts.append(f"{vis}def orb{d}Get (i : Nat) : {ty} :=\n  {bst}")

    for d in (2, 3, 4):
        parts.append(fmt_nat_list(f"step{d}Wits", steps[d], per_line=10, private=private))
    for ch in range(3):
        parts.append(fmt_nat_list(f"step5Wits{ch}", step5_chunks[ch], per_line=10, private=private))
    for ch in range(6):
        parts.append(fmt_nat_list(f"step6Wits{ch}", step6_chunks[ch], per_line=10, private=private))

    return "\n\n".join(parts)


def main():
    orbs, steps, step5_chunks, step6_chunks = build_all()
    if "--write-data" in sys.argv:
        out_path = Path(__file__).resolve().parent.parent / "src" / "C12CertTiesData.lean"
        body = emit_data_block(orbs, steps, step5_chunks, step6_chunks, private=False)
        header = """/-!
# C12CertTiesData: Zero-Import Pure Data Tables for `C12CertTies`

Deterministic orbit tables and explicit witness streams generated by `gen/gen_c12_ties.py`
for Section 11.4 (the 236 supporting-triple tie orbits on 6 rows x 8 labels).
Zero imports, zero `set_option`, zero banned tokens, O(log N) BST lookups.
-/

namespace C1.CertTies

"""
        footer = "\n\nend C1.CertTies\n"
        out_path.write_text(header + body + footer, encoding="utf-8")
        print(f"Wrote {out_path} ({out_path.stat().st_size} bytes)")
    elif "--emit-snippet" in sys.argv:
        idx = sys.argv.index("--emit-snippet")
        out_path = Path(sys.argv[idx + 1])
        body = emit_data_block(orbs, steps, step5_chunks, step6_chunks, private=True)
        out_path.write_text(body + "\n", encoding="utf-8")
        print(f"Wrote snippet {out_path} ({out_path.stat().st_size} bytes)")
    else:
        body = emit_data_block(orbs, steps, step5_chunks, step6_chunks, private=True)
        print(f"Generated Lean data block: {len(body)} bytes, {body.count(chr(10)) + 1} lines")


if __name__ == "__main__":
    main()
