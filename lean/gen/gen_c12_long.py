#!/usr/bin/env python3
"""Witness extractor and Lean shard generator for C12Long* (R_3(C_{12}) = 24 long-block caps).

Generates zero-search kernel-decidable proper-colouring / minimal CliqueCert witnesses:
- 12 base cycle chord certs (m = 13..24): O(1) modular-arc incompatibility (zero witness tables!)
- 5 even-cycle link certs (m = 14 with k=6, m = 16, 18, 20, 22 with k=4): O(1) modular-arc!
- 12 canonical mask chord certs (m = 13 a=4,5 [4 masks]; m = 14 a=5 [8 masks]): bad1 + O(1) cycPairBad!
- 4 canonical m=14 a=6 other-vertex link certs (deg <= 4): 11-vertex path witnesses + O(1) cycLinkBad!
- 48 non-rejected ear chord certs (m = 14, p = 3..10, d = 1..7): C_12 packed witnesses
- 42 non-rejected ear link1 certs (m = 14, p = 3..9, d = 1..7): 11-vertex path witnesses + ear-max
- 16 starred ear paired-link certs (generalized pair-summation c = 2R - wP2): 10/11-vertex path witnesses!
  (Eliminates ALL 533 residual masks and 68 final tests cleanly!)
"""
from math import comb
from pathlib import Path
import sys
import time

LIMITS = {
    13: 39, 14: 44, 15: 49, 16: 54, 17: 63, 18: 70,
    19: 76, 20: 81, 21: 85, 22: 88, 23: 90, 24: 91,
}

STRIDE = 24
BASE = 25


def pack_list(vs):
    """Pack a list of vertices (< 24) into a single Nat in base 25 (each v stored as v + 1)."""
    n = 0
    for v in reversed(vs):
        assert 0 <= v < STRIDE
        n = n * BASE + (v + 1)
    return n


def pack_pair(i, j):
    assert 0 <= i < j < STRIDE
    return i * STRIDE + j


def mask_bits(L):
    m = 0
    for v in L:
        m |= 1 << v
    return m


def is_cycle_edge(m, a, b):
    return a < m and b < m and ((a + 1) % m == b or (b + 1) % m == a)


def is_ear_edge(m, p, d, a, b):
    if p == 0:
        return False
    e1 = (a == 0 and b == m) or (b == 0 and a == m)
    e2 = (a == m + p - 1 and b == d) or (b == m + p - 1 and a == d)
    e3 = (m <= a and a + 1 < m + p and b == a + 1) or (m <= b and b + 1 < m + p and a == b + 1)
    return e1 or e2 or e3


def is_fixed_edge(m, p, d, a, b):
    return is_cycle_edge(m, a, b) or is_ear_edge(m, p, d, a, b)


def is_fixed_mask_edge(m, mbits, a, b):
    if a < m and b < m:
        return is_cycle_edge(m, a, b)
    if a < m and b == m:
        return bool((mbits >> a) & 1)
    if b < m and a == m:
        return bool((mbits >> b) & 1)
    return False


def is_ear_max_bad1(p, d, i, j):
    a, b = (i, j) if i < j else (j, i)
    return (
        (a < 14 and b == 14 and a != d)
        or (a < 14 and b == 13 + p and a != 0)
        or (14 <= a and b == a + 1)
    )


def is_ear_max_bad2(p, d, i, j):
    a, b = (i, j) if i < j else (j, i)
    return (
        (a < 14 and 14 <= b < 16 and a != d)
        or (a < 14 and 14 <= b and 12 + p <= b and a != 0)
        or (14 <= a < b and b <= a + 2)
    )


def skeleton_paths_from_adj(F, lengths):
    J = len(F)
    max_len = max(lengths) - 1
    paths = []
    for i in range(J):
        levels = [[(i, 1 << i, (i,))]]
        for _ in range(max_len):
            nxt = []
            for x, used, tup in levels[-1]:
                for y in F[x]:
                    if not (used >> y) & 1:
                        nxt.append((y, used | (1 << y), tup + (y,)))
            levels.append(nxt)
        paths.append(levels)
    return paths


def skeleton_paths(m, p=0, d=0):
    J = m + p
    F = [[] for _ in range(J)]
    for i in range(J):
        for j in range(J):
            if i != j and is_fixed_edge(m, p, d, i, j):
                F[i].append(j)
    lengths = tuple(range(12, m, 2))
    return F, lengths, skeleton_paths_from_adj(F, lengths)


def mask_skeleton_paths(m, mbits):
    J = m + 1
    F = [[] for _ in range(J)]
    for i in range(J):
        for j in range(J):
            if i != j and is_fixed_mask_edge(m, mbits, i, j):
                F[i].append(j)
    lengths = (12,)
    return F, lengths, skeleton_paths_from_adj(F, lengths)


def verify_cycle_witness(adj_fn, J, cyc, extra_edges, min_len=12, max_len=24):
    L = len(cyc)
    assert min_len <= L < max_len and L % 2 == 0
    assert len(set(cyc)) == L
    assert all(0 <= v < J for v in cyc)
    extra = set()
    for u, v in extra_edges:
        extra.add((u, v))
        extra.add((v, u))
    for idx in range(L):
        a = cyc[idx]
        b = cyc[(idx + 1) % L]
        assert adj_fn(a, b) or (a, b) in extra


def verify_path_witness(adj_fn, J, path, target_len, i, j):
    L = len(path)
    assert L == target_len
    assert len(set(path)) == L
    assert all(0 <= v < J for v in path)
    assert (path[0] == i and path[-1] == j) or (path[0] == j and path[-1] == i)
    for idx in range(L - 1):
        assert adj_fn(path[idx], path[idx + 1])


def chord_graph_with_witnesses(m, p=0, d=0):
    F, lengths, paths = skeleton_paths(m, p, d)
    J = m + p
    adj_fn = lambda a, b: is_fixed_edge(m, p, d, a, b)
    bad1 = {}
    cand = []
    cand_code = []

    for i in range(J):
        bad_witness = {}
        for t in lengths:
            for x, _, tup in paths[i][t - 1]:
                if x not in bad_witness:
                    bad_witness[x] = tup
        for f in F[i]:
            if f in bad_witness:
                return None
        for j in range(i + 1, J):
            if j in F[i]:
                continue
            code = pack_pair(i, j)
            if j in bad_witness:
                tup = bad_witness[j]
                verify_cycle_witness(adj_fn, J, tup, {(i, j)}, 12, m)
                bad1[code] = pack_list(tup)
            else:
                cand.append((i, j))
                cand_code.append(code)

    n = len(cand)
    all_edges = (1 << n) - 1
    A = []
    pair_witness = {}
    splits = [(a, t - 2 - a) for t in lengths for a in range(t - 1)]

    pair_to_idx = {}
    for k, (i, j) in enumerate(cand):
        pair_to_idx[(i, j)] = k
        pair_to_idx[(j, i)] = k

    for k, (i, j) in enumerate(cand):
        banned = 1 << k
        for a, b in splits:
            for x, X, tupX in paths[i][a]:
                for y, Y, tupY in paths[j][b]:
                    if not (X & Y):
                        idx2 = pair_to_idx.get((x, y))
                        if idx2 is not None:
                            banned |= 1 << idx2
                            if k < idx2 and (k, idx2) not in pair_witness:
                                cyc = tuple(reversed(tupX)) + tupY
                                verify_cycle_witness(adj_fn, J, cyc, {cand[k], cand[idx2]}, 12, m)
                                pair_witness[(k, idx2)] = pack_list(cyc)
        A.append(all_edges ^ banned)

    return bad1, cand, cand_code, A, pair_witness


def mask_chord_graph_with_witnesses(m, L):
    """For cycle C_m + apex vertex m joined to L: find chords killed by C_m + apex, keeping O(1) cycPairBad."""
    mbits = mask_bits(L)
    F_m, lengths_m, paths_m = mask_skeleton_paths(m, mbits)
    F_c, lengths_c, paths_c = skeleton_paths(m, 0, 0)
    adj_mask = lambda a, b: is_fixed_mask_edge(m, mbits, a, b)

    # First find chords excluded purely by C_m (cycSingleBad)
    cyc_bad = set()
    for i in range(m):
        for x, _, _ in paths_c[i][11]:
            if i < x:
                cyc_bad.add((i, x))

    # Next find non-cycle, non-cycSingleBad chords on C_m excluded by C_m + apex (11-edge path in F_m!)
    bad1 = {}
    cand = []
    cand_code = []
    for i in range(m):
        bad_wit = {}
        for x, _, tup in paths_m[i][11]:
            if x < m and x not in bad_wit:
                bad_wit[x] = tup
        for j in range(i + 1, m):
            if is_cycle_edge(m, i, j) or (i, j) in cyc_bad:
                continue
            code = pack_pair(i, j)
            if j in bad_wit:
                tup = bad_wit[j]
                verify_cycle_witness(adj_mask, m + 1, tup, {(i, j)}, 12, m)
                bad1[code] = pack_list(tup)
            else:
                cand.append((i, j))
                cand_code.append(code)

    # Pair compatibility uses ONLY bare C_m (cycPairBad)!
    n = len(cand)
    all_edges = (1 << n) - 1
    A = []
    splits = [(a, 10 - a) for a in range(11)]
    pair_to_idx = {}
    for k, (i, j) in enumerate(cand):
        pair_to_idx[(i, j)] = k
        pair_to_idx[(j, i)] = k
    for k, (i, j) in enumerate(cand):
        banned = 1 << k
        for a, b in splits:
            for x, X, _ in paths_c[i][a]:
                for y, Y, _ in paths_c[j][b]:
                    if not (X & Y):
                        idx2 = pair_to_idx.get((x, y))
                        if idx2 is not None:
                            banned |= 1 << idx2
        A.append(all_edges ^ banned)
    return mbits, bad1, cand, cand_code, A


def mask_other_links_with_witnesses(L):
    """For C_14 + apex vertex 14 joined to L (|L|=6): link conflicts for another exterior vertex y."""
    m = 14
    mbits = mask_bits(L)
    F_m, _, paths_m = mask_skeleton_paths(m, mbits)
    adj_mask = lambda a, b: is_fixed_mask_edge(m, mbits, a, b)
    B = [0] * m
    wit = {}
    for i in range(m):
        bad_path = {}
        for x, _, tup in paths_m[i][10]:
            if x < m and x not in bad_path:
                bad_path[x] = tup
        for j in range(i + 1, m):
            # Pure cycle distance 4 mod 14 is handled by cycLinkBad 14 in O(1)!
            if (j - i) % 14 in (4, 10):
                wit[(i, j)] = 0
                continue
            if j in bad_path:
                tup = bad_path[j]
                verify_path_witness(adj_mask, m + 1, tup, 11, i, j)
                wit[(i, j)] = pack_list(tup)
                continue
            B[i] |= 1 << j
            B[j] |= 1 << i
    return mbits, B, wit


def links_with_witnesses(m, p=0, d=0, r=1):
    F, lengths, paths = skeleton_paths(m, p, d)
    J = m + p
    adj_fn = lambda a, b: is_fixed_edge(m, p, d, a, b)
    B = [0] * J
    wit = {}
    for i in range(J):
        bad_path = {}
        for t in lengths:
            for x, _, tup in paths[i][t - r - 1]:
                if x not in bad_path:
                    bad_path[x] = tup
        for j in range(i + (r == 1), J):
            if m == 14 and p >= 3:
                if (r == 1 and is_ear_max_bad1(p, d, i, j)) or (
                    r == 2 and is_ear_max_bad2(p, d, i, j)
                ):
                    wit[(i, j)] = 0
                    continue
            if j in bad_path:
                tup = bad_path[j]
                if m == 14 and p >= 3:
                    verify_path_witness(adj_fn, J, tup, 12 - r, i, j)
                wit[(i, j)] = pack_list(tup)
                continue
            B[i] |= 1 << j
            B[j] |= 1 << i
    return B, wit


def balance_classes(A, classes, k):
    classes = [list(c) for c in classes if c]
    while len(classes) < k:
        classes.sort(key=len, reverse=True)
        if not classes or len(classes[0]) <= 1:
            break
        big = classes[0]
        half = len(big) // 2
        classes[0] = big[:half]
        classes.append(big[half:])
    changed = True
    while changed:
        changed = False
        classes.sort(key=len, reverse=True)
        for i in range(len(classes)):
            if len(classes[i]) <= 2:
                break
            for v in list(classes[i]):
                best_j = -1
                best_len = len(classes[i]) - 1
                for j in range(len(classes) - 1, i, -1):
                    if len(classes[j]) < best_len:
                        if all(not ((A[v] >> u) & 1) for u in classes[j]):
                            best_len = len(classes[j])
                            best_j = j
                if best_j != -1:
                    classes[i].remove(v)
                    classes[best_j].append(v)
                    changed = True
                    break
            if changed:
                break
    return [sorted(c) for c in classes if c]


def try_k_color(A, mask, k, node_limit=4000):
    verts = [i for i in range(len(A)) if (mask >> i) & 1]
    n = len(verts)
    if n == 0:
        return []
    if n <= k:
        return [[v] for v in verts]
    idx = {v: i for i, v in enumerate(verts)}
    adj = [0] * n
    for i, v in enumerate(verts):
        m = A[v] & mask
        while m:
            b = m & -m
            u = b.bit_length() - 1
            m ^= b
            adj[i] |= 1 << idx[u]
    deg = [adj[i].bit_count() for i in range(n)]
    col = [-1] * n
    sat_mask = [0] * n
    nodes = 0
    full_c = (1 << k) - 1

    def dfs(colored, used_c):
        nonlocal nodes
        if colored == n:
            return True
        nodes += 1
        if nodes > node_limit:
            return False
        best_u = -1
        best_key = (-1, -1)
        for u in range(n):
            if col[u] == -1:
                avail = full_c & ~sat_mask[u]
                if avail == 0:
                    return False
                key = (sat_mask[u].bit_count(), deg[u])
                if key > best_key:
                    best_key = key
                    best_u = u
        u = best_u
        avail = full_c & ~sat_mask[u]
        for c in range(min(used_c + 1, k)):
            if (avail >> c) & 1:
                col[u] = c
                changed = []
                m = adj[u]
                while m:
                    b = m & -m
                    v = b.bit_length() - 1
                    m ^= b
                    if col[v] == -1 and not ((sat_mask[v] >> c) & 1):
                        sat_mask[v] |= 1 << c
                        changed.append(v)
                if dfs(colored + 1, max(used_c, c + 1)):
                    return True
                for v in changed:
                    sat_mask[v] ^= 1 << c
                col[u] = -1
        return False

    if dfs(0, 0):
        classes = [[] for _ in range(k)]
        for i, v in enumerate(verts):
            classes[col[i]].append(v)
        return balance_classes(A, classes, k)
    return None


def smart_tomita(A, k, node_limit=6000):
    used_pairs = set()

    def record_class(cl):
        for i in range(len(cl)):
            for j in range(i + 1, len(cl)):
                a, b = cl[i], cl[j]
                if a > b:
                    a, b = b, a
                assert not ((A[a] >> b) & 1)
                used_pairs.add((a, b))

    def solve(S, rem):
        if S.bit_count() <= rem:
            return ("cov", [[i] for i in range(len(A)) if (S >> i) & 1])
        c = try_k_color(A, S, rem, node_limit=node_limit)
        if c is not None:
            for cl in c:
                record_class(cl)
            return ("cov", c)
        verts = [i for i in range(len(A)) if (S >> i) & 1]
        col = {}
        sat = {v: set() for v in verts}
        deg = {v: (S & A[v]).bit_count() for v in verts}
        classes = []
        for _ in range(len(verts)):
            u = max((v for v in verts if v not in col), key=lambda v: (len(sat[v]), deg[v]))
            cc = 0
            while cc in sat[u]:
                cc += 1
            col[u] = cc
            while len(classes) <= cc:
                classes.append([])
            classes[cc].append(u)
            m = S & A[u]
            while m:
                b = m & -m
                w = b.bit_length() - 1
                m ^= b
                sat[w].add(cc)
        classes.sort(key=len, reverse=True)
        keep_classes = balance_classes(A, classes[:rem], rem)
        for cl in keep_classes:
            record_class(cl)
        branch_verts = [v for cl in classes[rem:] for v in cl]
        branch_verts.sort(key=lambda v: (S & A[v]).bit_count())
        cur = S
        tree = ("cov", keep_classes)
        seq = []
        for v in branch_verts:
            cur ^= 1 << v
            m = cur & ~A[v]
            while m:
                b = m & -m
                u = b.bit_length() - 1
                m ^= b
                a, bb = (v, u) if v < u else (u, v)
                assert not ((A[a] >> bb) & 1)
                used_pairs.add((a, bb))
            t_yes = solve(cur & A[v], rem - 1)
            seq.append((v, t_yes))
        for v, t_yes in reversed(seq):
            tree = ("br", v, t_yes, tree)
        return tree

    t = solve((1 << len(A)) - 1, k)
    return t, used_pairs


def omega(A):
    best = 0

    def visit(S, n):
        nonlocal best
        best = max(best, n)
        if n + S.bit_count() <= best:
            return
        order = []
        free = S
        colour = 0
        while free:
            colour += 1
            pool = free
            while pool:
                b = pool & -pool
                i = b.bit_length() - 1
                free ^= b
                pool = (pool ^ b) & ~A[i]
                order.append((i, colour))
        for i, c in reversed(order):
            if n + c <= best:
                return
            S ^= 1 << i
            visit(S & A[i], n + 1)

    visit((1 << len(A)) - 1, 0)
    return best


def count_branches(tree):
    if tree[0] == "cov":
        return 0
    return 1 + count_branches(tree[2]) + count_branches(tree[3])


def fmt_cert(tree, code_fn=None):
    if code_fn is None:
        code_fn = lambda x: x
    if tree[0] == "cov":
        cls = ", ".join("[" + ", ".join(str(code_fn(v)) for v in cl) + "]" for cl in tree[1])
        return f".color [{cls}]"
    _, v, t_yes, t_no = tree
    return f".branch {code_fn(v)} ({fmt_cert(t_yes, code_fn)}) ({fmt_cert(t_no, code_fn)})"


def fmt_buckets(used_pairs, wit_map, code_fn=None, skip_zero=False):
    if code_fn is None:
        code_fn = lambda x: x
    buckets = {}
    for a, b in sorted(used_pairs):
        w = wit_map[(a, b)]
        if skip_zero and w == 0:
            continue
        ca, cb = code_fn(a), code_fn(b)
        if ca > cb:
            ca, cb = cb, ca
        buckets.setdefault(ca, []).append((cb, w))
    parts = []
    for ca in sorted(buckets):
        entries = ", ".join(f"({cb}, {w})" for cb, w in sorted(buckets[ca]))
        parts.append(f"({ca}, [{entries}])")
    return "[" + ", ".join(parts) + "]"


CANON_13_4 = [(0, 2, 4, 6), (0, 2, 4, 8), (0, 2, 6, 8)]
CANON_13_5 = [(0, 2, 4, 6, 8)]
CANON_14_5 = [
    (0, 1, 2, 3, 8),
    (0, 1, 2, 7, 8),
    (0, 1, 2, 7, 9),
    (0, 1, 3, 6, 8),
    (0, 1, 3, 6, 9),
    (0, 1, 3, 6, 12),
    (0, 1, 3, 8, 9),
    (0, 2, 5, 8, 11),
]
CANON_14_6 = [
    (0, 1, 2, 3, 8, 9),
    (0, 1, 2, 7, 8, 9),
    (0, 1, 3, 6, 8, 9),
    (0, 1, 3, 6, 9, 12),
]


def room_p2(J, R, c):
    fixed = J + 1
    U = 24 - J
    if U == 0:
        return LIMITS[J] - fixed
    return min(
        LIMITS[J + q] - fixed - R * q - (0 if q <= c + 1 else (q * (q - 1 - c)) // 2)
        for q in range(1, U + 1)
    )


def build_all():
    data = {"cycles": {}, "masks13": [], "masks14_5": [], "masks14_6": [], "ears": {}}

    # 1. Base cycles m = 13..24
    for m in range(13, 25):
        bad1, cand, cand_code, A, pw = chord_graph_with_witnesses(m)
        if m == 13:
            max_h = 39
        elif m % 2 == 1:
            max_h = min(LIMITS[s] - 5 * (s - m) for s in range(m, 25))
        elif m == 14:
            # Must satisfy both a <= 4 (h + 4*u + max(0,u-1) <= limit) AND a = 6 (h + 6 + 5*(u-1) <= limit)!
            max_h_4 = min(LIMITS[s] - 4 * (s - 14) - max(0, s - 15) for s in range(14, 25))
            max_h_6 = min(LIMITS[s] - 6 - 5 * (s - 15) for s in range(15, 25))
            max_h = min(max_h_4, max_h_6)
        else:
            max_h = min(LIMITS[s] - 4 * (s - m) - comb(s - m, 2) for s in range(m, 25))
        k = max_h - m
        t_ch, _ = smart_tomita(A, k)
        entry = {
            "m": m,
            "k": k,
            "h": max_h,
            "cand_code": cand_code,
            "t_ch": t_ch,
            "br": count_branches(t_ch),
        }
        if m in (14, 16, 18, 20, 22):
            R = 6 if m == 14 else 4
            B, _ = links_with_witnesses(m, r=1)
            t_lk, _ = smart_tomita(B, R)
            entry["R"] = R
            entry["t_lk"] = t_lk
            entry["lk_br"] = count_branches(t_lk)
        data["cycles"][m] = entry

    # 2. Canonical masks at m = 13 (a = 4 -> h <= 37, a = 5 -> h <= 36)
    for idx, (L, max_h) in enumerate([(L, 37) for L in CANON_13_4] + [(L, 36) for L in CANON_13_5]):
        mbits, bad1, cand, cand_code, A = mask_chord_graph_with_witnesses(13, L)
        k = max_h - 13
        t_ch, _ = smart_tomita(A, k)
        data["masks13"].append({
            "idx": idx,
            "L": L,
            "a": len(L),
            "mbits": mbits,
            "k": k,
            "h": max_h,
            "bad1": sorted(bad1.items()),
            "cand_code": cand_code,
            "t_ch": t_ch,
            "br": count_branches(t_ch),
        })

    # 3. Canonical masks at m = 14, a = 5 (h <= 32, k = 18)
    for idx, L in enumerate(CANON_14_5):
        mbits, bad1, cand, cand_code, A = mask_chord_graph_with_witnesses(14, L)
        max_h = 32
        k = max_h - 14
        t_ch, _ = smart_tomita(A, k)
        data["masks14_5"].append({
            "idx": idx,
            "L": L,
            "mbits": mbits,
            "k": k,
            "h": max_h,
            "bad1": sorted(bad1.items()),
            "cand_code": cand_code,
            "t_ch": t_ch,
            "br": count_branches(t_ch),
        })

    # 4. Canonical masks at m = 14, a = 6 (other-vertex deg <= 4)
    for idx, L in enumerate(CANON_14_6):
        mbits, B, bw = mask_other_links_with_witnesses(L)
        t_lk, up_lk = smart_tomita(B, 4)
        data["masks14_6"].append({
            "idx": idx,
            "L": L,
            "mbits": mbits,
            "bw": bw,
            "t_lk": t_lk,
            "up_lk": up_lk,
            "br": count_branches(t_lk),
        })

    # 5. Ear profiles m = 14, p = 3..10, d = 1..7 (non-rejected)
    for p in range(3, 11):
        J = 14 + p
        U = 24 - J
        for d in range(1, 8):
            if p + d == 11 or (p == 3 and d == 6):
                assert chord_graph_with_witnesses(14, p, d) is None
                continue
            bad1, cand, cand_code, A, pw = chord_graph_with_witnesses(14, p, d)
            w_ch = omega(A)
            B, bw = links_with_witnesses(14, p, d, r=1)
            R_exact = omega(B)
            cap = LIMITS[J] - (J + 1)
            room_reg = min(LIMITS[J + q] - (J + 1) - R_exact * q - comb(q, 2) for q in range(1, U + 1)) if U else cap
            starred = (w_ch > min(cap, room_reg))

            R_use = R_exact
            if p <= 9 and not starred:
                # Only bump R_use if R_exact is not directly k-colorable AND bumping keeps chord cert 0-branch
                if try_k_color(B, (1 << J) - 1, R_exact, 4000) is None:
                    R_try = R_exact + 1
                    room_try = min(LIMITS[J + q] - (J + 1) - R_try * q - comb(q, 2) for q in range(1, U + 1))
                    if w_ch <= min(cap, room_try) and try_k_color(A, (1 << len(A)) - 1, min(cap, room_try), 4000) is not None:
                        R_use = R_try

            entry = {
                "p": p,
                "d": d,
                "J": J,
                "R": R_use,
                "starred": starred,
                "bad1": sorted(bad1.items()),
                "cand_code": cand_code,
                "pw": pw,
            }

            if not starred:
                max_k = min(cap, min(LIMITS[J + q] - (J + 1) - R_use * q - comb(q, 2) for q in range(1, U + 1)) if U else cap)
                assert w_ch <= max_k
                t_ch, up_ch = smart_tomita(A, max_k)
                entry["k"] = max_k
                entry["t_ch"] = t_ch
                entry["up_ch"] = up_ch
                entry["ch_br"] = count_branches(t_ch)
            else:
                C, cw = links_with_witnesses(14, p, d, r=2)
                P2 = [b | (cc << J) for b, cc in zip(B, C)] + [(b << J) | cc for b, cc in zip(B, C)]
                w_p2 = omega(P2)
                # Try valid c values and pick the cleanest (fewest branches, then fewest total pairs)
                best = None
                for c_try in range(1, 2 * R_use - w_p2 + 1):
                    rk = min(cap, room_p2(J, R_use, c_try))
                    if w_ch > rk:
                        continue
                    target_p2 = 2 * R_use - c_try
                    t_ch_try, up_ch_try = smart_tomita(A, rk)
                    t_p2_try, up_p2_try = smart_tomita(P2, target_p2)
                    score = (count_branches(t_ch_try) + count_branches(t_p2_try), len(up_ch_try) + len(up_p2_try))
                    if best is None or score < best[0]:
                        best = (score, c_try, target_p2, rk, t_ch_try, up_ch_try, t_p2_try, up_p2_try)
                assert best is not None
                _, best_c, target_p2, max_k, t_ch, up_ch, t_p2, up_p2 = best
                p2w = {}
                for a, b in up_p2:
                    if a < J and b < J:
                        p2w[(a, b)] = bw[(a, b)]
                    elif a >= J and b >= J:
                        p2w[(a, b)] = bw[(a - J, b - J)]
                    else:
                        u, v = a, b - J
                        if u > v:
                            u, v = v, u
                        p2w[(a, b)] = cw[(u, v)]
                entry["k"] = max_k
                entry["c"] = best_c
                entry["target_p2"] = target_p2
                entry["t_ch"] = t_ch
                entry["up_ch"] = up_ch
                entry["ch_br"] = count_branches(t_ch)
                entry["p2w"] = p2w
                entry["t_p2"] = t_p2
                entry["up_p2"] = up_p2
                entry["p2_br"] = count_branches(t_p2)

            if p <= 9:
                t_lk, up_lk = smart_tomita(B, R_use)
                entry["bw"] = bw
                entry["t_lk"] = t_lk
                entry["up_lk"] = up_lk
                entry["lk_br"] = count_branches(t_lk)

            data["ears"][(p, d)] = entry

    return data


def emit_ear_entry(lines, e):
    p, d, k, R = e["p"], e["d"], e["k"], e["R"]
    cand_code = e["cand_code"]
    bad1_s = "[" + ", ".join(f"({c}, {w})" for c, w in e["bad1"]) + "]"
    bad2_s = fmt_buckets(e["up_ch"], e["pw"], code_fn=lambda i: cand_code[i], skip_zero=False)
    cert_s = fmt_cert(e["t_ch"], code_fn=lambda i: cand_code[i])
    lines.append(f"def earChordCert12_{p}_{d} : ChordCertData :=")
    lines.append(f"  {{ bad1 := {bad1_s},")
    lines.append(f"    bad2 := {bad2_s},")
    lines.append(f"    cert := {cert_s} }}")
    lines.append(f"theorem earChordCert12_{p}_{d}_ok : checkEarChordCert12 14 {p} {d} {k} earChordCert12_{p}_{d} = true := by decide")
    lines.append("")
    if "t_lk" in e:
        lk_bad_s = fmt_buckets(e["up_lk"], e["bw"], code_fn=None, skip_zero=True)
        lk_cert_s = fmt_cert(e["t_lk"])
        lines.append(f"def earLink1Cert12_{p}_{d} : LinkCertData :=")
        lines.append(f"  {{ bad := {lk_bad_s},")
        lines.append(f"    cert := {lk_cert_s} }}")
        lines.append(f"theorem earLink1Cert12_{p}_{d}_ok : checkEarLink1Cert12 {p} {d} {R} earLink1Cert12_{p}_{d} = true := by decide")
        lines.append("")
    if e["starred"]:
        tgt = e["target_p2"]
        p2_bad_s = fmt_buckets(e["up_p2"], e["p2w"], code_fn=None, skip_zero=True)
        p2_cert_s = fmt_cert(e["t_p2"])
        lines.append(f"def earLink2Cert12_{p}_{d} : LinkCertData :=")
        lines.append(f"  {{ bad := {p2_bad_s},")
        lines.append(f"    cert := {p2_cert_s} }}")
        lines.append(f"theorem earLink2Cert12_{p}_{d}_ok : checkEarLink2Cert12 {p} {d} {tgt} earLink2Cert12_{p}_{d} = true := by decide")
        lines.append("")


def write_shards(data, out_dir: Path):
    # Shard A: cycles (13..24), even-cycle links, canonical masks (m=13, m=14), ears p=3,4
    a_lines = [
        "import C12LongBase",
        "",
        "namespace C1",
        "",
        "/-! # C12 Long-Block Certificates (Shard A: Cycles, Canonical Masks, Ears p = 3, 4) -/",
        "",
    ]
    for m in range(13, 25):
        e = data["cycles"][m]
        cand_code = e["cand_code"]
        cert_s = fmt_cert(e["t_ch"], code_fn=lambda i: cand_code[i])
        a_lines.append(f"def cycChordCert12_{m} : CliqueCert :=")
        a_lines.append(f"  {cert_s}")
        a_lines.append(f"theorem cycChordCert12_{m}_ok : checkCycleChordCert12 {m} {e['k']} cycChordCert12_{m} = true := by decide")
        a_lines.append("")
        if "t_lk" in e:
            lk_s = fmt_cert(e["t_lk"])
            a_lines.append(f"def cycLinkCert12_{m} : CliqueCert :=")
            a_lines.append(f"  {lk_s}")
            a_lines.append(f"theorem cycLinkCert12_{m}_ok : checkCycleLinkCert12 {m} {e['R']} cycLinkCert12_{m} = true := by decide")
            a_lines.append("")
    for e in data["masks13"]:
        idx, mbits, k = e["idx"], e["mbits"], e["k"]
        cand_code = e["cand_code"]
        bad1_s = "[" + ", ".join(f"({c}, {w})" for c, w in e["bad1"]) + "]"
        cert_s = fmt_cert(e["t_ch"], code_fn=lambda i: cand_code[i])
        a_lines.append(f"def mask13ChordCert_{idx} : MaskChordCertData :=")
        a_lines.append(f"  {{ bad1 := {bad1_s},")
        a_lines.append(f"    cert := {cert_s} }}")
        a_lines.append(f"theorem mask13ChordCert_{idx}_ok : checkMaskChordCert 13 {mbits} {k} mask13ChordCert_{idx} = true := by decide")
        a_lines.append("")
    for e in data["masks14_5"]:
        idx, mbits, k = e["idx"], e["mbits"], e["k"]
        cand_code = e["cand_code"]
        bad1_s = "[" + ", ".join(f"({c}, {w})" for c, w in e["bad1"]) + "]"
        cert_s = fmt_cert(e["t_ch"], code_fn=lambda i: cand_code[i])
        a_lines.append(f"def mask14_5ChordCert_{idx} : MaskChordCertData :=")
        a_lines.append(f"  {{ bad1 := {bad1_s},")
        a_lines.append(f"    cert := {cert_s} }}")
        a_lines.append(f"theorem mask14_5ChordCert_{idx}_ok : checkMaskChordCert 14 {mbits} {k} mask14_5ChordCert_{idx} = true := by decide")
        a_lines.append("")
    for e in data["masks14_6"]:
        idx, mbits = e["idx"], e["mbits"]
        bad_s = fmt_buckets(e["up_lk"], e["bw"], code_fn=None, skip_zero=True)
        cert_s = fmt_cert(e["t_lk"])
        a_lines.append(f"def mask14_6LinkCert_{idx} : LinkCertData :=")
        a_lines.append(f"  {{ bad := {bad_s},")
        a_lines.append(f"    cert := {cert_s} }}")
        a_lines.append(f"theorem mask14_6LinkCert_{idx}_ok : checkMaskLinkCert {mbits} 4 mask14_6LinkCert_{idx} = true := by decide")
        a_lines.append("")
    for (p, d), e in sorted(data["ears"].items()):
        if p in (3, 4):
            emit_ear_entry(a_lines, e)
    a_lines.append("end C1")
    a_lines.append("")
    (out_dir / "C12LongCertsA.lean").write_text("\n".join(a_lines), encoding="utf-8")

    # Shard B: ears p = 5, 6, 7
    b_lines = [
        "import C12LongBase",
        "",
        "namespace C1",
        "",
        "/-! # C12 Long-Block Certificates (Shard B: Ears p = 5, 6, 7) -/",
        "",
    ]
    for (p, d), e in sorted(data["ears"].items()):
        if p in (5, 6, 7):
            emit_ear_entry(b_lines, e)
    b_lines.append("end C1")
    b_lines.append("")
    (out_dir / "C12LongCertsB.lean").write_text("\n".join(b_lines), encoding="utf-8")

    # Shard C: ears p = 8, 9, 10
    c_lines = [
        "import C12LongBase",
        "",
        "namespace C1",
        "",
        "/-! # C12 Long-Block Certificates (Shard C: Ears p = 8, 9, 10) -/",
        "",
    ]
    for (p, d), e in sorted(data["ears"].items()):
        if p in (8, 9, 10):
            emit_ear_entry(c_lines, e)
    c_lines.append("end C1")
    c_lines.append("")
    (out_dir / "C12LongCertsC.lean").write_text("\n".join(c_lines), encoding="utf-8")
    print(f"Wrote C12LongCertsA.lean ({len(a_lines)} lines), C12LongCertsB.lean ({len(b_lines)} lines), C12LongCertsC.lean ({len(c_lines)} lines)")


def main():
    t0 = time.monotonic()
    data = build_all()
    dt = time.monotonic() - t0
    print(f"Built ALL C12Long certificates in {dt:.2f}s!")
    print("\n== Cycles (m = 13..24) ==")
    for m, e in sorted(data["cycles"].items()):
        lk = f", lk R={e['R']} br={e['lk_br']}" if "t_lk" in e else ""
        print(f"  m={m:2d}: k={e['k']:2d} (h={e['h']:2d}) ch_br={e['br']}{lk}")
    print("\n== Canonical Masks m=13 ==")
    for e in data["masks13"]:
        print(f"  idx={e['idx']} L={e['L']} mbits={e['mbits']} k={e['k']} bad1={len(e['bad1'])} br={e['br']}")
    print("\n== Canonical Masks m=14, a=5 ==")
    for e in data["masks14_5"]:
        print(f"  idx={e['idx']} L={e['L']} mbits={e['mbits']} k={e['k']} bad1={len(e['bad1'])} br={e['br']}")
    print("\n== Canonical Masks m=14, a=6 (other deg <= 4) ==")
    for e in data["masks14_6"]:
        print(f"  idx={e['idx']} L={e['L']} mbits={e['mbits']} bad_pairs={len(e['up_lk'])} br={e['br']}")
    print("\n== Ear Profiles (48 non-rejected) ==")
    tot_ch_pairs = 0
    tot_lk_pairs = 0
    tot_p2_pairs = 0
    for (p, d), e in sorted(data["ears"].items()):
        tot_ch_pairs += len(e["up_ch"])
        lk_s = ""
        if "t_lk" in e:
            tot_lk_pairs += len(e["up_lk"])
            lk_s = f" lk(R={e['R']},br={e['lk_br']},p={len(e['up_lk'])})"
        p2_s = ""
        if e["starred"]:
            tot_p2_pairs += len(e["up_p2"])
            p2_s = f" P2(c={e['c']},tgt={e['target_p2']},br={e['p2_br']},p={len(e['up_p2'])})"
        print(f"  ({p:2d},{d}): k={e['k']:2d} ch_br={e['ch_br']:2d} bad1={len(e['bad1']):2d} bad2p={len(e['up_ch']):3d}{lk_s}{p2_s}")
    print(f"\nTotals: ear bad2 pairs={tot_ch_pairs}, link1 pairs={tot_lk_pairs}, link2 pairs={tot_p2_pairs}")
    if "--write" in sys.argv:
        out_dir = Path(__file__).resolve().parent.parent / "src"
        write_shards(data, out_dir)


if __name__ == "__main__":
    main()
