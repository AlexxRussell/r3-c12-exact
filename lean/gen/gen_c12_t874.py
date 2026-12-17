#!/usr/bin/env python3
"""Zero-search witness & proper-coloring certificate extractor for T(8,7,4) (Paper Section 10).

Generates kernel-decidable witnesses and CliqueCert / ExactCliquesCert trees for:
  Part A (Long blocks, Section 10.3):
    1. 7 bare cycle chord certs + 7 bare cycle link certs (m = 13..19, O(1) modular, 0 witness tables)
    2. 33 non-rejected ear chord certs, 22 ear link1 certs (m+p < 19), 2 ear link2 certs ((13,2,3),(13,2,5))
    3. 23 single-mark cycle chord certs:
         - m=13: pairs (0,5),(0,6) -> cap 34
         - m=14: pairs (0,1),(0,3),(0,5),(0,6),(0,7) -> cap <= 31; 8 canonical 5-marks -> <= 24; 4 canonical 6-marks -> <= 23
         - m=15: pairs (0,6),(0,7) -> cap 39
         - m=17: pairs (0,6),(0,8) -> cap <= 47
    4. Residual (13,19,4): 3 ExactCliquesCerts for U in {(0,2,4,6),(0,2,4,8),(0,2,6,8)} + 81 off-V pair witnesses for C0, C1
    5. Residual (13,18,5), (13,19,5), (15,19,5):
         - 2 off-U single-bad tables for U=(0,2,4,6,8) at m=13, 15
         - 7 second-mark pair certs at m=13 + 9 second-mark pair certs at m=15
  Part B (Short 13 contact skeletons, Section 10.6):
    - Exact L(u,v) single-path witness tables for all 13 canonical skeletons
    - 4 three-mark nonport chord CliqueCerts (333->3, 334->5, 335->8, 344->8)
    - 9 four-mark no-spoke nonport chord CliqueCerts (2222..2333 -> 0,1,3,4,4,5,5,5,6; 2225 support in {7,8,9,10})
    - 18 spoke-present remaining-chord CliqueCerts + spoke-ear two-path incompatibility witnesses
"""
from itertools import combinations, product
from math import comb
from pathlib import Path
import sys


def t874_floor(s):
    q, b = divmod(19 - s, 5)
    return 58 - 12 * q - (b + 1) ** 2 // 3


def is_forb_len(m, t):
    if m % 2 == 0:
        return 12 <= t < m and t % 2 == 0
    return (12 <= t < m and t % 2 == 0) or t > m


def cw_dist(m, x, y):
    return (y + m - x) % m


def pack_list(vs, base=21):
    n = 0
    for v in reversed(vs):
        assert 0 <= v < base - 1
        n = n * base + (v + 1)
    return n


def pack_pair(i, j, stride=20):
    assert 0 <= i < j < stride
    return i * stride + j


def is_cycle_edge(m, a, b):
    return a < m and b < m and ((a + 1) % m == b or (b + 1) % m == a)


def is_ear_edge(m, p, d, a, b):
    if p == 0:
        return False
    e1 = (a == 0 and b == m) or (b == 0 and a == m)
    e2 = (a == m + p - 1 and b == d) or (b == m + p - 1 and a == d)
    e3 = (m <= a and a + 1 < m + p and b == a + 1) or (m <= b and b + 1 < m + p and a == b + 1)
    return e1 or e2 or e3


def is_fixed_ear(m, p, d, a, b):
    return is_cycle_edge(m, a, b) or is_ear_edge(m, p, d, a, b)


def is_fixed_marked(m, mask, a, b):
    if is_cycle_edge(m, a, b):
        return True
    if a == m and b in mask:
        return True
    if b == m and a in mask:
        return True
    return False


def is_ear_max_bad1(m, p, d, i, j):
    a, b = (i, j) if i < j else (j, i)
    return (
        (a < m and b == m and a != d)
        or (a < m and b == m + p - 1 and a != 0)
        or (m <= a and b == a + 1)
    )


def is_ear_max_bad2(m, p, d, i, j):
    a, b = (i, j) if i < j else (j, i)
    return (
        (a < m and m <= b < m + 2 and a != d)
        or (a < m and m <= b and m + p - 2 <= b and a != 0)
        or (m <= a < b and b <= a + 2)
    )


def is_odd_cyc_bad(m, r, i, j):
    return m % 2 == 1 and i < m and j < m and i != j and min(cw_dist(m, i, j), cw_dist(m, j, i)) < r + 1


def cyc_single_bad(m, i, j):
    return is_forb_len(m, cw_dist(m, i, j) + 1) or is_forb_len(m, cw_dist(m, j, i) + 1)


def cyc_link_bad(m, i, j):
    if i == j:
        return False
    return is_forb_len(m, cw_dist(m, i, j) + 2) or is_forb_len(m, cw_dist(m, j, i) + 2)


def disjoint_cw_arcs(m, x1, y1, x2, y2):
    if y1 == x2 or y2 == x1:
        return False
    d1 = cw_dist(m, x1, y1)
    d2 = cw_dist(m, y1, x2)
    d3 = cw_dist(m, x2, y2)
    d4 = cw_dist(m, y2, x1)
    return d1 + d2 + d3 + d4 == m and is_forb_len(m, d1 + d3 + 2)


def cyc_pair_orient(m, a, b, c, d):
    return (
        disjoint_cw_arcs(m, b, c, d, a)
        or disjoint_cw_arcs(m, b, c, a, d)
        or disjoint_cw_arcs(m, c, b, d, a)
        or disjoint_cw_arcs(m, c, b, a, d)
    )


def cyc_pair_bad(m, c1, c2):
    if c1 == c2:
        return False
    u1, v1 = divmod(c1, 20)
    u2, v2 = divmod(c2, 20)
    return cyc_pair_orient(m, u1, v1, u2, v2) or cyc_pair_orient(m, u1, v1, v2, u2)


# === Clique upper bound and proper-coloring certificate engine ===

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


def smart_tomita(A, k, node_limit=4000, init_mask=None):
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

    full = (1 << len(A)) - 1 if init_mask is None else init_mask
    t = solve(full, k)
    return t, used_pairs


def exact_cliques_cert(A, target_cliques, k):
    """Build ExactCliquesCert certifying that every k-clique in A equals one of target_cliques (sets of indices)."""
    used_pairs = set()

    def record_class(cl):
        for i in range(len(cl)):
            for j in range(i + 1, len(cl)):
                a, b = cl[i], cl[j]
                if a > b:
                    a, b = b, a
                assert not ((A[a] >> b) & 1)
                used_pairs.add((a, b))

    def solve(S, rem, cands):
        # cands = list of remaining target cliques (as frozensets of indices inside S)
        verts = [i for i in range(len(A)) if (S >> i) & 1]
        if not cands:
            # Must have omega(S) <= rem - 1!
            t, up = smart_tomita(A, rem - 1, init_mask=S)
            used_pairs.update(up)
            return ("kill", t)
        if len(cands) == 1 and len(verts) == rem:
            assert set(verts) == set(cands[0])
            return ("exact", sorted(verts))
        # Prefer branching on a vertex NOT in any remaining target clique (kills withV immediately!)
        union_cands = set().union(*cands)
        outside = [v for v in verts if v not in union_cands]
        if outside:
            v = min(outside, key=lambda x: (S & A[x]).bit_count())
        else:
            # Pick a vertex that splits cands cleanly
            v = next(x for x in verts if any(x in c for c in cands) and any(x not in c for c in cands))
        cur = S ^ (1 << v)
        m = cur & ~A[v]
        while m:
            b = m & -m
            u = b.bit_length() - 1
            m ^= b
            a, bb = (v, u) if v < u else (u, v)
            assert not ((A[a] >> bb) & 1)
            used_pairs.add((a, bb))
        cands_yes = [c - {v} for c in cands if v in c]
        cands_no = [c for c in cands if v not in c]
        t_yes = solve(cur & A[v], rem - 1, cands_yes)
        t_no = solve(cur, rem, cands_no)
        return ("ebr", v, t_yes, t_no)

    t = solve((1 << len(A)) - 1, k, [frozenset(c) for c in target_cliques])
    return t, used_pairs


def omega_exact(A):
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


# === Skeleton path generation and witness verification (Long blocks) ===

def skeleton_paths_generic(J, adj_fn, max_len):
    F = [[j for j in range(J) if j != i and adj_fn(i, j)] for i in range(J)]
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
    return F, paths


def verify_cycle_witness(m, J, adj_fn, cyc, extra_edges):
    L = len(cyc)
    assert is_forb_len(m, L), (m, L)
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


def verify_path_witness(m, J, adj_fn, path, r, i, j):
    L = len(path)
    t = L + r
    assert is_forb_len(m, t), (m, L, r, t)
    assert len(set(path)) == L
    assert all(0 <= v < J for v in path)
    assert (path[0] == i and path[-1] == j) or (path[0] == j and path[-1] == i)
    for idx in range(L - 1):
        assert adj_fn(path[idx], path[idx + 1])


def ear_chord_graph(m, p, d):
    J = m + p
    lengths = [t for t in range(12, J + 1) if is_forb_len(m, t)]
    adj_fn = lambda a, b: is_fixed_ear(m, p, d, a, b)
    F, paths = skeleton_paths_generic(J, adj_fn, max(lengths) - 1)
    bad1 = {}
    cand = []
    cand_code = []
    for i in range(J):
        bad_w = {}
        for t in lengths:
            for x, _, tup in paths[i][t - 1]:
                if x not in bad_w:
                    bad_w[x] = tup
        for f in F[i]:
            if f in bad_w:
                return None
        for j in range(i + 1, J):
            if j in F[i]:
                continue
            code = pack_pair(i, j)
            if j in bad_w:
                tup = bad_w[j]
                verify_cycle_witness(m, J, adj_fn, tup, {(i, j)})
                bad1[code] = pack_list(tup)
            else:
                cand.append((i, j))
                cand_code.append(code)
    n = len(cand)
    all_e = (1 << n) - 1
    A = []
    pw = {}
    splits = [(a, t - 2 - a) for t in lengths for a in range(t - 1)]
    p2i = {}
    for k, (i, j) in enumerate(cand):
        p2i[(i, j)] = k
        p2i[(j, i)] = k
    for k, (i, j) in enumerate(cand):
        banned = 1 << k
        for a, b in splits:
            for x, X, tupX in paths[i][a]:
                for y, Y, tupY in paths[j][b]:
                    if not (X & Y):
                        idx2 = p2i.get((x, y))
                        if idx2 is not None:
                            banned |= 1 << idx2
                            if k < idx2 and (k, idx2) not in pw:
                                cyc = tuple(reversed(tupX)) + tupY
                                verify_cycle_witness(m, J, adj_fn, cyc, {cand[k], cand[idx2]})
                                pw[(k, idx2)] = pack_list(cyc)
        A.append(all_e ^ banned)
    return bad1, cand, cand_code, A, pw


def ear_links_graph(m, p, d, r=1):
    J = m + p
    lengths = [t for t in range(12, J + r + 1) if is_forb_len(m, t)]
    adj_fn = lambda a, b: is_fixed_ear(m, p, d, a, b)
    _, paths = skeleton_paths_generic(J, adj_fn, max(lengths) - r - 1)
    B = [0] * J
    wit = {}
    for i in range(J):
        bad_p = {}
        for t in lengths:
            for x, _, tup in paths[i][t - r - 1]:
                if x not in bad_p:
                    bad_p[x] = tup
        for j in range(i + (r == 1), J):
            if is_odd_cyc_bad(m, r, i, j):
                wit[(i, j)] = 0
                continue
            if (r == 1 and is_ear_max_bad1(m, p, d, i, j)) or (
                r == 2 and is_ear_max_bad2(m, p, d, i, j)
            ):
                wit[(i, j)] = 0
                continue
            if j in bad_p:
                tup = bad_p[j]
                verify_path_witness(m, J, adj_fn, tup, r, i, j)
                wit[(i, j)] = pack_list(tup)
                continue
            B[i] |= 1 << j
            B[j] |= 1 << i
    return B, wit


def marked_cycle_graph(m, mask):
    """Cycle C_m + vertex m joined to mask. Returns witnesses ONLY for chords inside Fin m not already killed by bare cycle."""
    J = m + 1
    lengths = [t for t in range(12, J + 1) if is_forb_len(m, t)]
    mask_set = set(mask)
    adj_fn = lambda a, b: is_fixed_marked(m, mask_set, a, b)
    F, paths = skeleton_paths_generic(J, adj_fn, max(lengths) - 1)
    bad1 = {}
    cand = []
    cand_code = []
    for i in range(m):
        bad_w = {}
        for t in lengths:
            for x, _, tup in paths[i][t - 1]:
                if x not in bad_w:
                    bad_w[x] = tup
        for j in range(i + 1, m):
            if is_cycle_edge(m, i, j):
                continue
            code = pack_pair(i, j)
            if cyc_single_bad(m, i, j):
                continue
            if j in bad_w:
                tup = bad_w[j]
                verify_cycle_witness(m, J, adj_fn, tup, {(i, j)})
                bad1[code] = pack_list(tup)
            else:
                cand.append((i, j))
                cand_code.append(code)
    n = len(cand)
    all_e = (1 << n) - 1
    A = []
    pw = {}
    splits = [(a, t - 2 - a) for t in lengths for a in range(t - 1)]
    p2i = {}
    for k, (i, j) in enumerate(cand):
        p2i[(i, j)] = k
        p2i[(j, i)] = k
    for k, (i, j) in enumerate(cand):
        banned = 1 << k
        # First include O(1) bare cycle pair incompatibilities (marked w=0)
        for idx2 in range(n):
            if idx2 != k and cyc_pair_bad(m, cand_code[k], cand_code[idx2]):
                banned |= 1 << idx2
                if k < idx2:
                    pw[(k, idx2)] = 0
        for a, b in splits:
            for x, X, tupX in paths[i][a]:
                for y, Y, tupY in paths[j][b]:
                    if not (X & Y):
                        idx2 = p2i.get((x, y))
                        if idx2 is not None:
                            banned |= 1 << idx2
                            if k < idx2 and (k, idx2) not in pw:
                                cyc = tuple(reversed(tupX)) + tupY
                                verify_cycle_witness(m, J, adj_fn, cyc, {cand[k], cand[idx2]})
                                pw[(k, idx2)] = pack_list(cyc)
        A.append(all_e ^ banned)
    return bad1, cand, cand_code, A, pw


def two_mark_cycle_graph(m, mask1, mask2):
    """Intersection of marked_cycle_graph(m, mask1) and marked_cycle_graph(m, mask2).
    bad1 entries are (code, which, w) with which in {0, 1}.
    pw entries are (which, w) or 0 if cyc_pair_bad.
    """
    b1_1, c_1, cc_1, A_1, pw_1 = marked_cycle_graph(m, mask1)
    b1_2, c_2, cc_2, A_2, pw_2 = marked_cycle_graph(m, mask2)
    idx1 = {c: i for i, c in enumerate(cc_1)}
    idx2 = {c: i for i, c in enumerate(cc_2)}
    bad1 = {}
    cand = []
    cand_code = []
    for i in range(m):
        for j in range(i + 1, m):
            if is_cycle_edge(m, i, j) or cyc_single_bad(m, i, j):
                continue
            code = pack_pair(i, j)
            if code in b1_1:
                bad1[code] = (0, b1_1[code])
            elif code in b1_2:
                bad1[code] = (1, b1_2[code])
            else:
                cand.append((i, j))
                cand_code.append(code)
    n = len(cand)
    A = []
    pw = {}
    for a in range(n):
        ca = cand_code[a]
        i1a, i2a = idx1[ca], idx2[ca]
        row = 0
        for b in range(n):
            if a == b:
                continue
            cb = cand_code[b]
            i1b, i2b = idx1[cb], idx2[cb]
            ok1 = (A_1[i1a] >> i1b) & 1
            ok2 = (A_2[i2a] >> i2b) & 1
            if ok1 and ok2:
                row |= 1 << b
            elif a < b:
                if cyc_pair_bad(m, ca, cb):
                    pw[(a, b)] = (0, 0)
                elif not ok1:
                    u, v = (i1a, i1b) if i1a < i1b else (i1b, i1a)
                    pw[(a, b)] = (0, pw_1[(u, v)])
                else:
                    u, v = (i2a, i2b) if i2a < i2b else (i2b, i2a)
                    pw[(a, b)] = (1, pw_2[(u, v)])
        A.append(row)
    return bad1, cand, cand_code, A, pw


def valid_mask_pairs(m, a, space):
    for S in combinations(space, a):
        if all(not cyc_link_bad(m, i, j) for i, j in combinations(S, 2)):
            yield S


# === Part B: 13 Contact Skeletons (verify_t874_short14_gold.py) ===

SKEL4_WORDS = [
    (2, 2, 2, 2), (2, 2, 2, 3), (2, 2, 2, 4), (2, 2, 3, 3), (2, 3, 2, 3),
    (2, 2, 2, 5), (2, 2, 3, 4), (2, 3, 2, 4), (2, 3, 3, 3),
]
SKEL3_WORDS = [(3, 3, 3), (3, 3, 4), (3, 3, 5), (3, 4, 4)]


def build_skeleton_13(gaps):
    k = len(gaps)
    c = sum(gaps)
    M = [sum(gaps[:i]) for i in range(k)]
    Mset = set(M)
    n = c + (2 if k == 3 else 1)
    I = sorted(set(range(n)) - Mset)
    adj = [set() for _ in range(n)]
    for i in range(c):
        adj[i].add((i + 1) % c)
        adj[(i + 1) % c].add(i)
    for i in range(c, n):
        for j in M:
            adj[i].add(j)
            adj[j].add(i)
    if k == 3:
        adj[c].add(c + 1)
        adj[c + 1].add(c)

    # Enumerate all fixed simple paths keeping one tuple per (i, j, mask)
    paths = [[{} for _ in range(n)] for _ in range(n)]

    def visit(start, cur, mask, tup):
        if mask not in paths[start][cur]:
            paths[start][cur][mask] = tup
        for nxt in sorted(adj[cur]):
            if not (mask >> nxt) & 1:
                visit(start, nxt, mask | (1 << nxt), tup + (nxt,))

    for i in range(n):
        visit(i, i, 1 << i, (i,))

    # L[i][j] and max fixed path witness for every i < j
    L = [[0] * n for _ in range(n)]
    L_wit = {}
    for i in range(n):
        for j in range(i + 1, n):
            best_mask = max(paths[i][j].keys(), key=lambda m: m.bit_count())
            tup = paths[i][j][best_mask]
            Lij = max(0, c + 1 - len(tup))
            L[i][j] = L[j][i] = Lij
            # Verify path
            assert tup[0] == i and tup[-1] == j and len(set(tup)) == len(tup)
            for a, b in zip(tup, tup[1:]):
                assert b in adj[a]
            L_wit[(i, j)] = pack_list(tup, base=14)

    def find_incompat_wit(first, second):
        a, b, r = first
        u, v, t = second
        if {a, b} == {u, v}:
            if r + t > c:
                return (pack_list((a,), base=14), pack_list((b,), base=14))
            return None
        for x, y in ((u, v), (v, u)):
            for mA, tA in paths[a][x].items():
                for mB, tB in paths[b][y].items():
                    if not (mA & mB) and len(tA) + len(tB) - 2 + r + t > c:
                        # Verify!
                        assert tA[0] == a and tA[-1] == x
                        assert tB[0] == b and tB[-1] == y
                        assert set(tA).isdisjoint(set(tB))
                        for p1, p2 in zip(tA, tA[1:]):
                            assert p2 in adj[p1]
                        for p1, p2 in zip(tB, tB[1:]):
                            assert p2 in adj[p1]
                        return (pack_list(tA, base=14), pack_list(tB, base=14))
        return None

    edges_I = [(i, j) for i, j in combinations(I, 2) if j in adj[i]]
    chords = [(i, j) for i, j in combinations(I, 2) if j not in adj[i] and L[i][j] >= 1]
    word = "".join(map(str, gaps))

    # Compatibility graph on chords
    nc = len(chords)
    A = [0] * nc
    pw = {}
    for i in range(nc):
        for j in range(i + 1, nc):
            w = find_incompat_wit((chords[i][0], chords[i][1], 1), (chords[j][0], chords[j][1], 1))
            if w is None:
                A[i] |= 1 << j
                A[j] |= 1 << i
            else:
                pw[(i, j)] = w

    res = {
        "word": word,
        "gaps": gaps,
        "k": k,
        "c": c,
        "n": n,
        "M": M,
        "I": I,
        "L": L,
        "L_wit": L_wit,
        "edges_I": edges_I,
        "chords": chords,
        "chord_codes": [pack_pair(i, j, stride=14) for i, j in chords],
        "A": A,
        "pw": pw,
    }

    if k == 3:
        target = {"333": 3, "334": 5, "335": 8, "344": 8}[word]
        need_k = target + 1 - len(edges_I)
        assert omega_exact(A) <= need_k
        cert, used = smart_tomita(A, need_k)
        res["bound"] = target
        res["need_k"] = need_k
        res["cert"] = cert
        res["used"] = used
        return res

    # k == 4
    mids = sorted({v + 1 for v, g in zip(M, gaps) if g == 2} | {c})
    hubs = {"2224": [8], "2225": [8, 9], "2234": [9], "2324": [9]}.get(word, [])
    spokes = [idx for idx, (u, v) in enumerate(chords) if ({u, v} & set(mids)) and ({u, v} & set(hubs))]
    rem = [idx for idx in range(nc) if idx not in spokes]
    res["mids"] = mids
    res["hubs"] = hubs
    res["spokes"] = spokes

    # No-spoke bound
    no_spoke_target = {
        "2222": 0, "2223": 1, "2224": 3, "2233": 4, "2323": 4,
        "2225": 5, "2234": 5, "2324": 5, "2333": 6,
    }[word]
    res["no_spoke_target"] = no_spoke_target
    if word == "2225":
        assert all(set(chords[idx]) <= {7, 8, 9, 10} for idx in rem)
        assert all(set(e) <= {7, 8, 9, 10} for e in edges_I)
        res["no_spoke_cert"] = None
    else:
        rem_mask = sum(1 << idx for idx in rem)
        need_k = no_spoke_target - len(edges_I)
        assert need_k >= 0
        cert, used = smart_tomita(A, need_k, init_mask=rem_mask)
        res["no_spoke_need_k"] = need_k
        res["no_spoke_cert"] = cert
        res["no_spoke_used"] = used

    # Spoke-present certs + spoke-ear witnesses
    spoke_data = []
    for sp_idx in spokes:
        u, v = chords[sp_idx]
        h = u if u in hubs else v
        m_v = v if u in hubs else u
        other = [idx for idx in range(nc) if ((A[sp_idx] >> idx) & 1) and h not in chords[idx]]
        fixed_no_h = sum(1 for e in edges_I if h not in e)
        sp_target = 1 if c == 10 else 2
        need_k = sp_target - fixed_no_h
        assert need_k >= 0
        # For every chord idx NOT in other and NOT containing h (and != sp_idx), it is incompatible with sp_idx!
        incompat_with_sp = {}
        for idx in range(nc):
            if idx != sp_idx and h not in chords[idx] and not ((A[sp_idx] >> idx) & 1):
                w = find_incompat_wit((u, v, 1), (chords[idx][0], chords[idx][1], 1))
                assert w is not None
                incompat_with_sp[idx] = w
        other_mask = sum(1 << idx for idx in other)
        cert, used = smart_tomita(A, need_k, init_mask=other_mask)
        # Ear incompatibilities with spoke (u, v, 1) for r in {2, 3, 4}
        ear_incompat = []
        for i in range(n):
            for j in range(i + 1, n):
                for r in (2, 3, 4):
                    if L[i][j] < r:
                        continue  # already killed by L[i][j]
                    w = find_incompat_wit((u, v, 1), (i, j, r))
                    if w is not None:
                        ear_incompat.append((i, j, r, w[0], w[1]))
                    else:
                        # Must be one of the allowed exceptions!
                        assert r <= 3
                        if i in I and j in I:
                            assert h in (i, j) and r == 2
                            if word == "2225":
                                assert (h, i, j) in ((8, 8, 10), (9, 7, 9))
                        if r == 3 and ({i, j} & set(I)):
                            assert ({i, j} & set(I)) == {h}
                            if word == "2225":
                                assert (h, i, j) in ((8, 0, 8), (9, 6, 9))
        spoke_data.append({
            "sp_idx": sp_idx,
            "u": u,
            "v": v,
            "m_v": m_v,
            "h": h,
            "sp_target": sp_target,
            "need_k": need_k,
            "incompat_with_sp": incompat_with_sp,
            "cert": cert,
            "used": used,
            "ear_incompat": ear_incompat,
        })
    res["spoke_data"] = spoke_data
    return res


def build_all():
    out = {"cycles": {}, "ears": {}, "single_marks": {}, "res13_4": {}, "res5": {}, "skels4": {}, "skels3": {}}

    # 1. Bare cycles m = 13..19
    bare_targets = {
        13: (39, 5), 14: (37, 6), 15: (45, 5), 16: (30, 4),
        17: (51, 5), 18: (30, 4), 19: (57, 5),
    }
    for m, (h_tgt, R_tgt) in bare_targets.items():
        # Chord graph on Fin m using O(1) modular predicates
        cand = []
        cand_code = []
        for i in range(m):
            for j in range(i + 1, m):
                if not is_cycle_edge(m, i, j) and not cyc_single_bad(m, i, j):
                    cand.append((i, j))
                    cand_code.append(pack_pair(i, j))
        nc = len(cand)
        A = [0] * nc
        for a in range(nc):
            for b in range(a + 1, nc):
                if not cyc_pair_bad(m, cand_code[a], cand_code[b]):
                    A[a] |= 1 << b
                    A[b] |= 1 << a
        k = h_tgt - m
        assert omega_exact(A) <= k
        t_ch, _ = smart_tomita(A, k)
        # Link graph on Fin m
        B = [0] * m
        for i in range(m):
            for j in range(i + 1, m):
                if not cyc_link_bad(m, i, j):
                    B[i] |= 1 << j
                    B[j] |= 1 << i
        assert omega_exact(B) <= R_tgt
        t_lk, _ = smart_tomita(B, R_tgt)
        out["cycles"][m] = {"h": h_tgt, "k": k, "R": R_tgt, "cand_code": cand_code, "t_ch": t_ch, "t_lk": t_lk}

    # 2. Ears m in {13, 14, 15, 17}
    for m in (13, 14, 15, 17):
        for p in range(2 if m % 2 else 3, min(19 - m, 4 if m % 2 else 5) + 1):
            for d in range(p + 1 if m % 2 else 1, m // 2 + 1):
                res = ear_chord_graph(m, p, d)
                if res is None:
                    continue
                bad1, cand, cand_code, A, pw = res
                J = m + p
                w_ch = omega_exact(A)
                h_exact = J + 1 + w_ch
                need_link = J < 19
                entry = {
                    "m": m, "p": p, "d": d, "J": J,
                    "bad1": sorted(bad1.items()), "cand_code": cand_code, "pw": pw,
                }
                if need_link:
                    B, bw = ear_links_graph(m, p, d, r=1)
                    R_exact = omega_exact(B)
                    R_use = R_exact
                    if try_k_color(B, (1 << J) - 1, R_exact, 4000) is None:
                        if all(h_exact + (R_exact + 1) * q + comb(q, 2) < t874_floor(J + q) for q in range(20 - J)):
                            R_use = R_exact + 1
                    ok_simple = all(h_exact + R_use * q + comb(q, 2) < t874_floor(J + q) for q in range(20 - J))
                    if ok_simple:
                        max_h = min(t874_floor(J + q) - 1 - R_use * q - comb(q, 2) for q in range(20 - J))
                        entry["need_J"] = False
                    else:
                        C, cw = ear_links_graph(m, p, d, r=2)
                        P2 = [b | (cc << J) for b, cc in zip(B, C)] + [(b << J) | cc for b, cc in zip(B, C)]
                        J_exact = omega_exact(P2)
                        # We can relax J_use up to 2*R_use - 3 (or J_exact) as long as bound holds
                        J_use = J_exact
                        for j_try in range(J_exact, 2 * R_use):
                            c_def = 2 * R_use - j_try
                            if all(
                                h_exact + R_use * q + (max(0, q * (q - 1) - q * c_def) // 2 if q >= 2 else 0)
                                < t874_floor(J + q)
                                for q in range(20 - J)
                            ):
                                if try_k_color(P2, (1 << (2 * J)) - 1, j_try, 4000) is not None:
                                    J_use = j_try
                                    break
                        c_def = max(0, 2 * R_use - J_use)
                        max_h = min(
                            t874_floor(J + q) - 1 - R_use * q - (max(0, q * (q - 1) - q * c_def) // 2 if q >= 2 else 0)
                            for q in range(20 - J)
                        )
                        t_p2, up_p2 = smart_tomita(P2, J_use)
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
                        entry["need_J"] = True
                        entry["J_use"] = J_use
                        entry["c_def"] = c_def
                        entry["t_p2"] = t_p2
                        entry["up_p2"] = up_p2
                        entry["p2w"] = p2w
                    k_ch = max_h - (J + 1)
                    assert k_ch >= w_ch
                    t_ch, up_ch = smart_tomita(A, k_ch)
                    t_lk, up_lk = smart_tomita(B, R_use)
                    entry.update({
                        "h": max_h, "k": k_ch, "R": R_use,
                        "t_ch": t_ch, "up_ch": up_ch,
                        "bw": bw, "t_lk": t_lk, "up_lk": up_lk,
                    })
                else:
                    max_h = t874_floor(19) - 1
                    k_ch = max_h - (J + 1)
                    assert k_ch >= w_ch
                    t_ch, up_ch = smart_tomita(A, k_ch)
                    entry.update({"h": max_h, "k": k_ch, "R": 0, "need_J": False, "t_ch": t_ch, "up_ch": up_ch})
                out["ears"][(m, p, d)] = entry

    # 3. Single-mark cycle chord certs
    single_specs = [
        # m=13 pairs -> 34
        (13, (0, 5), 34), (13, (0, 6), 34),
        # m=14 pairs -> 33 (actual <= 31)
        (14, (0, 1), 33), (14, (0, 3), 33), (14, (0, 5), 33), (14, (0, 6), 33), (14, (0, 7), 33),
        # m=15 pairs -> 39
        (15, (0, 6), 39), (15, (0, 7), 39),
        # m=17 pairs -> 47
        (17, (0, 6), 47), (17, (0, 8), 47),
    ]
    # Add canonical m=14 5-marks (-> 28) and 6-marks (-> 23)
    for a, tgt in ((5, 28), (6, 23)):
        for S in valid_mask_pairs(14, a, range(14)):
            if min(tuple(sorted((i - k) * d % 14 for i in S)) for k in S for d in (-1, 1)) == S:
                single_specs.append((14, S, tgt))

    for m, mask, h_tgt in single_specs:
        bad1, cand, cand_code, A, pw = marked_cycle_graph(m, mask)
        k = h_tgt - m
        assert omega_exact(A) <= k, (m, mask, omega_exact(A), k)
        t_ch, up_ch = smart_tomita(A, k)
        out["single_marks"][(m, mask)] = {
            "m": m, "mask": mask, "h": h_tgt, "k": k,
            "bad1": sorted(bad1.items()), "cand_code": cand_code, "pw": pw,
            "t_ch": t_ch, "up_ch": up_ch,
        }

    # 4. Residual (13, 19, 4): ExactCliquesCerts for U in {(0,2,4,6), (0,2,4,8), (0,2,6,8)}
    def find_all_k_cliques(A, k):
        res = []
        n = len(A)
        def bt(S, rem, cur):
            if rem == 0:
                res.append(frozenset(cur))
                return
            while S.bit_count() >= rem:
                b = S & -S
                v = b.bit_length() - 1
                S ^= b
                bt(S & A[v], rem - 1, cur + (v,))
        bt((1 << n) - 1, k, ())
        return res

    c0_codes = None
    c1_codes = None
    for U in ((0, 2, 4, 6), (0, 2, 4, 8), (0, 2, 6, 8)):
        bad1, cand, cand_code, A, pw = marked_cycle_graph(13, U)
        cls = find_all_k_cliques(A, 21)
        assert len(cls) == (4 if U == (0, 2, 4, 6) else 1)
        cert, up = exact_cliques_cert(A, cls, 21)
        code_cliques = [sorted(cand_code[i] for i in c) for c in cls]
        if U == (0, 2, 4, 6):
            # Identify C0 (has (8,12)), C1 (has (0,10) and (9,12))
            for cc in code_cliques:
                if pack_pair(9, 12) in cc and pack_pair(8, 12) in cc:
                    c0_codes = cc
                elif pack_pair(9, 12) in cc and pack_pair(0, 10) in cc:
                    c1_codes = cc
        out["res13_4"][U] = {
            "bad1": sorted(bad1.items()), "cand_code": cand_code, "pw": pw,
            "cert": cert, "up": up, "code_cliques": code_cliques,
        }
    assert c0_codes is not None and c1_codes is not None

    # Build off-V pair kill witnesses for C0 and C1 (V = {0, 2, 4, 6, 8})
    V5 = {0, 2, 4, 6, 8}
    off_V_kills = {}
    for name, cc in (("C0", c0_codes), ("C1", c1_codes)):
        cc_set = set(cc)
        kills = {}
        for u in range(13):
            for v in range(u + 1, 13):
                if cyc_link_bad(13, u, v) or ({u, v} <= V5):
                    continue
                if (u, v) in ((9, 11), (10, 12)):
                    continue
                b1, _, ccp, Ap, pwp = marked_cycle_graph(13, (u, v))
                idxp = {c: i for i, c in enumerate(ccp)}
                # Find either single-bad chord in cc_set or pair-bad pair in cc_set
                found = None
                for c in cc:
                    if c in b1:
                        found = (c, 0, b1[c])
                        break
                if found is None:
                    for i1 in range(len(cc)):
                        for i2 in range(i1 + 1, len(cc)):
                            k1, k2 = idxp[cc[i1]], idxp[cc[i2]]
                            if not ((Ap[k1] >> k2) & 1):
                                a, b = (k1, k2) if k1 < k2 else (k2, k1)
                                w = pwp[(a, b)]
                                if w != 0:
                                    found = (cc[i1], cc[i2], w)
                                    break
                        if found is not None:
                            break
                assert found is not None, (name, (u, v))
                kills[(u, v)] = found
        off_V_kills[name] = kills
    out["res13_4"]["C0"] = c0_codes
    out["res13_4"]["C1"] = c1_codes
    out["res13_4"]["kills"] = off_V_kills

    # 5. Residual 5-mark U=(0,2,4,6,8) at m=13, 15
    U5 = (0, 2, 4, 6, 8)
    for m in (13, 15):
        b1, cand, cc, A, pw = marked_cycle_graph(m, U5)
        # All chords avoiding U5 with min < 9 must be killed (either cyc_single_bad or in b1)!
        off_u_bad = {}
        for i in range(m):
            for j in range(i + 1, m):
                if is_cycle_edge(m, i, j) or cyc_single_bad(m, i, j):
                    continue
                if i not in U5 and j not in U5 and i < 9:
                    code = pack_pair(i, j)
                    assert code in b1, (m, i, j)
                    off_u_bad[code] = b1[code]
        # Second-mark pair certs (canonical under reflection 8-i mod m)
        pair_certs = {}
        pairs_spec = (
            [((0, 9), 31), ((0, 11), 31), ((2, 9), 26), ((2, 10), 26), ((2, 11), 26), ((4, 9), 26), ((4, 10), 26)]
            if m == 13
            else [
                ((0, 9), 37), ((0, 11), 37), ((0, 13), 37),
                ((2, 9), 37), ((2, 10), 37), ((2, 11), 37), ((2, 13), 37),
                ((4, 10), 37), ((4, 11), 37),
            ]
        )
        for pair, h_tgt in pairs_spec:
            tb1, tcand, tcc, tA, tpw = two_mark_cycle_graph(m, U5, pair)
            k = h_tgt - m
            assert omega_exact(tA) <= k, (m, pair, omega_exact(tA), k)
            t_ch, up_ch = smart_tomita(tA, k)
            pair_certs[pair] = {
                "h": h_tgt, "k": k, "bad1": sorted(tb1.items()),
                "cand_code": tcc, "pw": tpw, "t_ch": t_ch, "up_ch": up_ch,
            }
        out["res5"][m] = {"off_u_bad": sorted(off_u_bad.items()), "pair_certs": pair_certs}

    # 6. Part B: 13 Contact Skeletons
    for gaps in SKEL4_WORDS:
        res = build_skeleton_13(gaps)
        out["skels4"][res["word"]] = res
    for gaps in SKEL3_WORDS:
        res = build_skeleton_13(gaps)
        out["skels3"][res["word"]] = res

    return out


# === Formatting helpers for Lean 4 ===

def fmt_cert(tree, code_fn=None):
    if code_fn is None:
        code_fn = lambda x: x
    if tree[0] == "cov":
        cls = ", ".join("[" + ", ".join(str(code_fn(v)) for v in cl) + "]" for cl in tree[1])
        return f".color [{cls}]"
    _, v, t_yes, t_no = tree
    return f".branch {code_fn(v)} ({fmt_cert(t_yes, code_fn)}) ({fmt_cert(t_no, code_fn)})"


def fmt_exact_cert(tree, code_fn):
    tag = tree[0]
    if tag == "kill":
        return f".kill ({fmt_cert(tree[1], code_fn)})"
    if tag == "exact":
        return ".exact [" + ", ".join(str(code_fn(v)) for v in tree[1]) + "]"
    _, v, t_yes, t_no = tree
    return f".branch {code_fn(v)} ({fmt_exact_cert(t_yes, code_fn)}) ({fmt_exact_cert(t_no, code_fn)})"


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


def fmt_buckets_tagged(used_pairs, wit_map, code_fn=None):
    if code_fn is None:
        code_fn = lambda x: x
    buckets = {}
    for a, b in sorted(used_pairs):
        which, w = wit_map[(a, b)]
        if w == 0:
            continue
        ca, cb = code_fn(a), code_fn(b)
        if ca > cb:
            ca, cb = cb, ca
        buckets.setdefault(ca, []).append((cb, which, w))
    parts = []
    for ca in sorted(buckets):
        entries = ", ".join(f"({cb}, {'true' if wh else 'false'}, {w})" for cb, wh, w in sorted(buckets[ca]))
        parts.append(f"({ca}, [{entries}])")
    return "[" + ", ".join(parts) + "]"


def fmt_buckets_pairwit(used_pairs, wit_map, code_fn=None):
    if code_fn is None:
        code_fn = lambda x: x
    buckets = {}
    for a, b in sorted(used_pairs):
        w1, w2 = wit_map[(a, b)]
        ca, cb = code_fn(a), code_fn(b)
        if ca > cb:
            ca, cb = cb, ca
        buckets.setdefault(ca, []).append((cb, w1, w2))
    parts = []
    for ca in sorted(buckets):
        entries = ", ".join(f"({cb}, {w1}, {w2})" for cb, w1, w2 in sorted(buckets[ca]))
        parts.append(f"({ca}, [{entries}])")
    return "[" + ", ".join(parts) + "]"


def count_nodes(tree):
    if tree[0] in ("cov", "exact"):
        return 1
    if tree[0] == "kill":
        return 1 + count_nodes(tree[1])
    return 1 + count_nodes(tree[2]) + count_nodes(tree[3])


def fmt_nat_list(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


def emit_short_data_lean(data):
    lines = []
    lines.append("/-! ### Generated L-Tables and Single-Path Witnesses for the 13 Contact Skeletons -/")
    lines.append("")
    # L-tables
    lines.append("def skel4LTable (id : Skel4Id) : List (List Nat) :=")
    lines.append("  match id with")
    for w in ["2222", "2223", "2224", "2233", "2323", "2225", "2234", "2324", "2333"]:
        L = data["skels4"][w]["L"]
        rows = ", ".join(fmt_nat_list(r) for r in L)
        lines.append(f"  | .w{w} => [{rows}]")
    lines.append("")
    lines.append("def skel3LTable (id : Skel3Id) : List (List Nat) :=")
    lines.append("  match id with")
    for w in ["333", "334", "335", "344"]:
        L = data["skels3"][w]["L"]
        rows = ", ".join(fmt_nat_list(r) for r in L)
        lines.append(f"  | .w{w} => [{rows}]")
    lines.append("")

    # L-path witnesses
    for w in ["2222", "2223", "2224", "2233", "2323", "2225", "2234", "2324", "2333"]:
        s = data["skels4"][w]
        wits = ", ".join(f"({i}, {j}, {pw})" for (i, j), pw in sorted(s["L_wit"].items()))
        lines.append(f"private def skel4LWit_{w} : List (Nat × Nat × Nat) := [{wits}]")
        lines.append(f"private theorem skel4LWit_{w}_ok : checkSkel4LWits .w{w} skel4LWit_{w} = true := by decide")
    lines.append("")
    for w in ["333", "334", "335", "344"]:
        s = data["skels3"][w]
        wits = ", ".join(f"({i}, {j}, {pw})" for (i, j), pw in sorted(s["L_wit"].items()))
        lines.append(f"private def skel3LWit_{w} : List (Nat × Nat × Nat) := [{wits}]")
        lines.append(f"private theorem skel3LWit_{w}_ok : checkSkel3LWits .w{w} skel3LWit_{w} = true := by decide")
    lines.append("")

    # 3-mark nonport chord certs
    lines.append("/-! ### Generated 3-Mark Nonport Chord Certificates -/")
    for w in ["333", "334", "335", "344"]:
        s = data["skels3"][w]
        code_fn = lambda idx, cc=s["chord_codes"]: cc[idx]
        bad2_s = fmt_buckets_pairwit(s["used"], s["pw"], code_fn)
        cert_s = fmt_cert(s["cert"], code_fn)
        lines.append(f"private def skel3ChordCert_{w} : ShortChordCertData :=")
        lines.append(f"  {{ bad2 := {bad2_s}, cert := {cert_s} }}")
        lines.append(f"private theorem skel3ChordCert_{w}_ok :")
        lines.append(f"    checkSkel3ChordCert .w{w} {s['need_k']} skel3ChordCert_{w} = true := by decide")
    lines.append("")

    # 4-mark no-spoke nonport chord certs (all except 2225)
    lines.append("/-! ### Generated 4-Mark No-Spoke Nonport Chord Certificates -/")
    for w in ["2222", "2223", "2224", "2233", "2323", "2234", "2324", "2333"]:
        s = data["skels4"][w]
        code_fn = lambda idx, cc=s["chord_codes"]: cc[idx]
        bad2_s = fmt_buckets_pairwit(s["no_spoke_used"], s["pw"], code_fn)
        cert_s = fmt_cert(s["no_spoke_cert"], code_fn)
        lines.append(f"private def skel4NoSpokeCert_{w} : ShortChordCertData :=")
        lines.append(f"  {{ bad2 := {bad2_s}, cert := {cert_s} }}")
        lines.append(f"private theorem skel4NoSpokeCert_{w}_ok :")
        lines.append(f"    checkSkel4NoSpokeCert .w{w} {s['no_spoke_need_k']} skel4NoSpokeCert_{w} = true := by decide")
    lines.append("")

    # 4-mark spoke-present certs and spoke-ear incompatibility witnesses
    lines.append("/-! ### Generated 4-Mark Spoke-Present Certificates and Spoke-Ear Witnesses -/")
    for w in ["2224", "2225", "2234", "2324"]:
        s = data["skels4"][w]
        code_fn = lambda idx, cc=s["chord_codes"]: cc[idx]
        for sd in s["spoke_data"]:
            mv, hv = sd["m_v"], sd["h"]
            inc_sp = ", ".join(
                f"({code_fn(idx)}, {w1}, {w2})"
                for idx, (w1, w2) in sorted(sd["incompat_with_sp"].items())
            )
            bad2_s = fmt_buckets_pairwit(sd["used"], s["pw"], code_fn)
            cert_s = fmt_cert(sd["cert"], code_fn)
            ear_w = ", ".join(
                f"({i}, {j}, {r}, {w1}, {w2})" for (i, j, r, w1, w2) in sd["ear_incompat"]
            )
            lines.append(f"private def skel4SpokeCert_{w}_{mv}_{hv} : ShortSpokeCertData :=")
            lines.append(f"  {{ incompatSpoke := [{inc_sp}],")
            lines.append(f"    bad2 := {bad2_s},")
            lines.append(f"    cert := {cert_s},")
            lines.append(f"    earIncompat := [{ear_w}] }}")
            lines.append(f"private theorem skel4SpokeCert_{w}_{mv}_{hv}_ok :")
            lines.append(
                f"    checkSkel4SpokeCert .w{w} {mv} {hv} {sd['need_k']} skel4SpokeCert_{w}_{mv}_{hv} = true := by decide"
            )
    lines.append("")
    return "\n".join(lines)


def emit_long_data_lean(data):
    lines = []

    # 1. Bare cycle chord & link certs (m = 13..19)
    lines.append("/-! ### Generated Bare-Cycle Chord and Link Certificates (`m = 13..19`) -/")
    for m in range(13, 20):
        e = data["cycles"][m]
        code_fn = lambda idx, cc=e["cand_code"]: cc[idx]
        lines.append(f"private def cycChordCert_{m} : CliqueCert := {fmt_cert(e['t_ch'], code_fn)}")
        lines.append(f"private theorem cycChordCert_{m}_ok : checkCycleChordCert {m} {e['k']} cycChordCert_{m} = true := by decide")
        lines.append(f"private def cycLinkCert_{m} : CliqueCert := {fmt_cert(e['t_lk'])}")
        lines.append(f"private theorem cycLinkCert_{m}_ok : checkCycleLinkCert {m} {e['R']} cycLinkCert_{m} = true := by decide")
    lines.append("")

    # 2. Ear chord, link1, and link2 certs
    lines.append("/-! ### Generated Ear Chord Certificates (33 non-rejected profiles) -/")
    for (m, p, d), e in sorted(data["ears"].items()):
        bad1_s = "[" + ", ".join(f"({c}, {w})" for c, w in e["bad1"]) + "]"
        code_fn = lambda idx, cc=e["cand_code"]: cc[idx]
        bad2_s = fmt_buckets(e["up_ch"], e["pw"], code_fn)
        cert_s = fmt_cert(e["t_ch"], code_fn)
        lines.append(f"private def earChordCert_{m}_{p}_{d} : ChordCertData :=")
        lines.append(f"  {{ bad1 := {bad1_s}, bad2 := {bad2_s}, cert := {cert_s} }}")
        lines.append(f"private theorem earChordCert_{m}_{p}_{d}_ok :")
        lines.append(f"    checkEarChordCert {m} {p} {d} {e['k']} earChordCert_{m}_{p}_{d} = true := by decide")
    lines.append("")

    lines.append("/-! ### Generated Ear Link1 Certificates (23 profiles with `m + p < 19`) -/")
    for (m, p, d), e in sorted(data["ears"].items()):
        if e["J"] >= 19:
            continue
        bad2_s = fmt_buckets(e["up_lk"], e["bw"], skip_zero=True)
        cert_s = fmt_cert(e["t_lk"])
        lines.append(f"private def earLinkCert_{m}_{p}_{d} : LinkCertData :=")
        lines.append(f"  {{ bad := {bad2_s}, cert := {cert_s} }}")
        lines.append(f"private theorem earLinkCert_{m}_{p}_{d}_ok :")
        lines.append(f"    checkEarLink1Cert {m} {p} {d} {e['R']} earLinkCert_{m}_{p}_{d} = true := by decide")
    lines.append("")

    lines.append("/-! ### Generated Ear Link2 Certificates (`(13,2,3)` and `(13,2,5)`) -/")
    for (m, p, d), e in sorted(data["ears"].items()):
        if not e["need_J"]:
            continue
        bad2_s = fmt_buckets(e["up_p2"], e["p2w"], skip_zero=True)
        cert_s = fmt_cert(e["t_p2"])
        lines.append(f"private def earLink2Cert_{m}_{p}_{d} : LinkCertData :=")
        lines.append(f"  {{ bad := {bad2_s}, cert := {cert_s} }}")
        lines.append(f"private theorem earLink2Cert_{m}_{p}_{d}_ok :")
        lines.append(f"    checkEarLink2Cert {m} {p} {d} {e['J_use']} earLink2Cert_{m}_{p}_{d} = true := by decide")
    lines.append("")

    # 3. Single-mark cycle chord certs
    lines.append("/-! ### Generated Single-Mark Cycle Chord Certificates (23 profiles) -/")
    for (m, mask), e in sorted(data["single_marks"].items()):
        tag = f"{m}_" + "_".join(str(x) for x in mask)
        bad1_s = "[" + ", ".join(f"({c}, {w})" for c, w in e["bad1"]) + "]"
        code_fn = lambda idx, cc=e["cand_code"]: cc[idx]
        bad2_s = fmt_buckets(e["up_ch"], e["pw"], code_fn, skip_zero=True)
        cert_s = fmt_cert(e["t_ch"], code_fn)
        lines.append(f"private def markCert_{tag} : ChordCertData :=")
        lines.append(f"  {{ bad1 := {bad1_s}, bad2 := {bad2_s}, cert := {cert_s} }}")
        lines.append(f"private theorem markCert_{tag}_ok :")
        lines.append(f"    checkMarkedChordCert {m} {fmt_nat_list(mask)} {e['k']} markCert_{tag} = true := by decide")
    lines.append("")

    # 4. Residual (13, 19, 4) ExactCliquesCerts and off-V kills
    lines.append("/-! ### Generated `(13, 19, 4)` Exact-21-Clique Certificates and Off-V Kill Witnesses -/")
    c0_s = fmt_nat_list(data["res13_4"]["C0"])
    c1_s = fmt_nat_list(data["res13_4"]["C1"])
    lines.append(f"private def res13_4_C0 : List Nat := {c0_s}")
    lines.append(f"private def res13_4_C1 : List Nat := {c1_s}")
    for U in ((0, 2, 4, 6), (0, 2, 4, 8), (0, 2, 6, 8)):
        tag = "_".join(str(x) for x in U)
        e = data["res13_4"][U]
        bad1_s = "[" + ", ".join(f"({c}, {w})" for c, w in e["bad1"]) + "]"
        code_fn = lambda idx, cc=e["cand_code"]: cc[idx]
        bad2_s = fmt_buckets(e["up"], e["pw"], code_fn, skip_zero=True)
        ecert_s = fmt_exact_cert(e["cert"], code_fn)
        allowed_s = "[" + ", ".join(fmt_nat_list(cc) for cc in e["code_cliques"]) + "]"
        lines.append(f"private def exact13_4_{tag}_allowed : List (List Nat) := {allowed_s}")
        lines.append(f"private def exact13_4_{tag} : ExactCertData :=")
        lines.append(f"  {{ bad1 := {bad1_s}, bad2 := {bad2_s}, cert := {ecert_s} }}")
        lines.append(f"private theorem exact13_4_{tag}_ok :")
        lines.append(
            f"    checkExactMarkedCert 13 {fmt_nat_list(U)} 21 exact13_4_{tag}_allowed exact13_4_{tag} = true := by decide"
        )
    for cname in ("C0", "C1"):
        kills = data["res13_4"]["kills"][cname]
        ks = ", ".join(f"({u}, {v}, {c1}, {c2}, {w})" for (u, v), (c1, c2, w) in sorted(kills.items()))
        lines.append(f"private def offVKills_{cname} : List (Nat × Nat × Nat × Nat × Nat) := [{ks}]")
        lines.append(f"private theorem offVKills_{cname}_ok :")
        lines.append(f"    checkOffVKills res13_4_{cname} offVKills_{cname} = true := by decide")
    lines.append("")

    # 5. Residual 5-mark U=(0,2,4,6,8) off-U single-bad and second-mark pair certs
    lines.append("/-! ### Generated 5-Mark Off-U Exclusions and Second-Mark Pair Certificates -/")
    for m in (13, 15):
        r5 = data["res5"][m]
        ob_s = "[" + ", ".join(f"({c}, {w})" for c, w in r5["off_u_bad"]) + "]"
        lines.append(f"private def offU5Bad_{m} : List (Nat × Nat) := {ob_s}")
        lines.append(f"private theorem offU5Bad_{m}_ok : checkOffU5Bad {m} offU5Bad_{m} = true := by decide")
        for (u, v), e in sorted(r5["pair_certs"].items()):
            bad1_s = "[" + ", ".join(f"({c}, {'true' if wh else 'false'}, {w})" for c, (wh, w) in e["bad1"]) + "]"
            code_fn = lambda idx, cc=e["cand_code"]: cc[idx]
            bad2_s = fmt_buckets_tagged(e["up_ch"], e["pw"], code_fn)
            cert_s = fmt_cert(e["t_ch"], code_fn)
            lines.append(f"private def twoMarkCert_{m}_{u}_{v} : TwoMarkCertData :=")
            lines.append(f"  {{ bad1 := {bad1_s}, bad2 := {bad2_s}, cert := {cert_s} }}")
            lines.append(f"private theorem twoMarkCert_{m}_{u}_{v}_ok :")
            lines.append(
                f"    checkTwoMarkChordCert {m} [0, 2, 4, 6, 8] [{u}, {v}] {e['k']} twoMarkCert_{m}_{u}_{v} = true := by decide"
            )
    lines.append("")
    return "\n".join(lines)


def main():
    data = build_all()
    if "--emit-short" in sys.argv:
        idx = sys.argv.index("--emit-short")
        text = emit_short_data_lean(data)
        if idx + 1 < len(sys.argv):
            Path(sys.argv[idx + 1]).write_text(text + "\n", encoding="utf-8")
            print(f"Wrote short data: {len(text)} bytes, {text.count(chr(10))} lines")
        else:
            print(text)
        return
    if "--emit-long" in sys.argv:
        idx = sys.argv.index("--emit-long")
        text = emit_long_data_lean(data)
        if idx + 1 < len(sys.argv):
            Path(sys.argv[idx + 1]).write_text(text + "\n", encoding="utf-8")
            print(f"Wrote long data: {len(text)} bytes, {text.count(chr(10))} lines")
        else:
            print(text)
        return
    short_text = emit_short_data_lean(data)
    long_text = emit_long_data_lean(data)
    print(f"Short Lean data: {len(short_text)} bytes, {short_text.count(chr(10))} lines")
    print(f"Long Lean data:  {len(long_text)} bytes, {long_text.count(chr(10))} lines")


if __name__ == "__main__":
    main()
