if not __debug__:
    raise RuntimeError('Run without optimization')

from collections import Counter
from itertools import combinations
from math import comb


counts = Counter()


def bits(a):
    while a:
        b = a & -a
        yield b.bit_length() - 1
        a ^= b


def omega(A, floor=0, start=None):
    """Maximum of floor and the clique number on the requested vertices."""
    counts['clique calls'] += 1
    best = floor

    def visit(S, n):
        nonlocal best
        best = max(best, n)
        order = []
        colour = 0
        remaining = S
        while remaining:
            colour += 1
            free = remaining
            while free:
                v = free & -free
                i = v.bit_length() - 1
                remaining ^= v
                free = (free ^ v) & ~A[i]
                order.append((i, colour))
        for i, c in reversed(order):
            if n + c <= best:
                break
            visit(S & A[i], n + 1)
            S ^= 1 << i

    visit((1 << len(A)) - 1 if start is None else start, 0)
    return best


def paths(F, lengths):
    """Endpoint masks for simple paths of the specified lengths."""
    results = [0] * len(F)
    last = max(lengths)

    def visit(i, x, used, length):
        if length in lengths:
            results[i] |= 1 << x
        if length < last:
            for y in bits(F[x] & ~used):
                visit(i, y, used | (1 << y), length + 1)

    for i in range(len(F)):
        visit(i, i, 1 << i, 0)
    return results


def extra_paths(F, lengths):
    """For each proposed extra edge, test paths using that edge exactly once.

    Store simple paths by root and length in the unmodified skeleton.
    Orient the extra edge from i to j. Two sides, possibly trivial, must
    have disjoint vertex sets. Record both directions of the resulting path.
    """
    last = max(lengths) - 1
    sides = [[[] for _ in range(last + 1)] for _ in F]

    def visit(i, x, used, length):
        sides[i][length].append((x, used))
        if length < last:
            for y in bits(F[x] & ~used):
                visit(i, y, used | (1 << y), length + 1)

    for i in range(len(F)):
        visit(i, i, 1 << i, 0)
    splits = [(l, d - 1 - l) for d in lengths for l in range(d)]

    def through(i, j):
        ans = [0] * len(F)
        for l, r in splits:
            right = sides[j][r]
            for x, s in sides[i][l]:
                for y, t in right:
                    if not s & t:
                        ans[x] |= 1 << y
                        ans[y] |= 1 << x
        return ans
    return through


def toggle(F, i, j):
    F[i] ^= 1 << j
    F[j] ^= 1 << i


def skeleton(m, p=0, d=0):
    F = [0] * (m+p)
    for i in range(m):
        toggle(F, i, (i+1) % m)
    if p:
        ear = [0, *range(m, m+p), d]
        for i, j in zip(ear, ear[1:]):
            toggle(F, i, j)
    return F


def candidates(F, forbidden):
    lengths = {t-1 for t in forbidden}
    bad = paths(F, lengths)
    if any(a & b for a, b in zip(F, bad)):
        return None
    E = [(i, j) for i, j in combinations(range(len(F)), 2)
         if not (F[i] | bad[i]) >> j & 1]
    # Index the edges at their smaller end to convert a path mask to
    # a conflict mask. Every candidate already passed the bare path test.
    index = [dict() for _ in F]
    ends = [0] * len(F)
    for k, (i, j) in enumerate(E):
        index[i][j] = 1 << k
        ends[i] |= 1 << j
    through = extra_paths(F, lengths)
    A = []
    for k, (i, j) in enumerate(E):
        keep = ((1 << len(E)) - 1) ^ (1 << k)
        for x, reach in enumerate(through(i, j)):
            for y in bits(reach & ends[x]):
                keep &= ~index[x][y]
        A.append(keep)
    # Check symmetry with row bit operations on the smaller conflict set.
    for i, row in enumerate(A):
        for j in bits(((1 << len(E)) - 1) ^ row):
            assert not (A[j] >> i) & 1
    return E, A


def masks(A, S, L=()):
    yield L
    while S:
        a = S & -S
        i = a.bit_length()-1
        S ^= a
        yield from masks(A, S & A[i], L + (i,))


def mask_filter(F, E, forbidden):
    """drop[i][j] records candidates excluded by a vertex seeing i,j."""
    lengths = {t-2 for t in forbidden}
    old = paths(F, lengths)
    all_edges = (1 << len(E)) - 1
    drop = [[all_edges if row >> j & 1 else 0 for j in range(len(F))]
            for row in old]
    through = extra_paths(F, lengths)
    for a, (i, j) in enumerate(E):
        for x, row in enumerate(through(i, j)):
            for y in bits(row):
                drop[x][y] |= 1 << a
    return drop


def allowed(L, drop, size):
    D = (1 << size) - 1
    for i, j in combinations(L, 2):
        D &= ~drop[i][j]
    return D


def limit(s):
    assert 13 <= s <= 24
    return 5*s - 26 if s < 17 else 91 - comb(25-s, 2)


def base(m):
    counts['cycles'] += 1
    F = skeleton(m)
    odd = m % 2
    bad = set(range(12, m, 2))
    E, A = candidates(F, bad)
    h = m + omega(A)
    offsets = {b-2 for b in bad}
    if odd:
        offsets.add(1)
    B = [((1 << m)-1) ^ (1 << i) ^ x for i, x in enumerate(paths(F, offsets))]
    r = omega(B)
    assert h <= 3*m if odd else r <= (6 if m == 14 else 4)
    print('cycle', m, h, r)
    restricted = [h]*(r+1)
    if m in (13, 14):
        drop = mask_filter(F, E, bad)
        for a in (4, 5) if odd else (5, 6):
            restricted[a] = 0
            for L in masks(B, (1 << m)-1):
                if len(L) != a:
                    continue
                counts['base trials'] += 1
                if L[0] != 0 or any(tuple(sorted((sgn*(i-j)) % m for i in L)) < L
                                    for sgn in (-1, 1) for j in L):
                    continue
                counts['canonical'] += 1
                val = m + omega(A, 0, allowed(L, drop, len(A)))
                restricted[a] = max(restricted[a], val)
                if a == 6:
                    G = F[:] + [0]
                    for i in L:
                        toggle(G, i, m)
                    H = paths(G, {10})
                    other = [B[i] & ~H[i] for i in range(m)]
                    assert omega(other) <= 4
        assert restricted == ([39]*4 + [37, 34] if odd else [37]*5 + [25, 24])
        print('by max mask', restricted)

    for s in range(m, 25):
        u = s-m
        for a in range(r+1):
            if odd:
                charge = sum(min(5, a+i) for i in range(u))
            elif m == 14:
                charge = a*u + max(0, u-1)
                if a == 6 and u:
                    charge = 6 + 5*(u-1)
            else:
                charge = a*u + comb(u, 2)
            assert restricted[a] + charge <= limit(s), (m, s, a, charge)


def residual_pairs(m, p, d, F, r):
    """Two links from an r-vertex path into Q. Loops allowed when r=2."""
    J = m+p
    B = [((1 << J)-1) & ~x for x in paths(F, {m-3-r})]
    for i in range(J):
        for j in range(i, J):
            if ((i < j < m and r > p) or
                (i < m <= j and ((j-m < r and i != d) or
                                 (J-1-j < r and i != 0))) or
                (m <= i < j and j-i <= r)):
                B[i] &= ~(1 << j)
                B[j] &= ~(1 << i)
    return B


def branch(p, d):
    counts['ears'] += 1
    m = 14
    Q = skeleton(m, p, d)
    edges = candidates(Q, {12})
    if edges is None:
        return '-'
    E, A = edges
    J = len(Q)
    fixed = J+1
    U = 24-J
    B = [x ^ (1 << i) for i, x in enumerate(residual_pairs(m, p, d, Q, 1))]
    R = omega(B)

    def room(r, saving=False):
        return min(limit(J+q)-fixed-r*q-comb(q, 2) + (q-1 if saving else 0)
                   for q in range(1, U+1))

    cap = limit(J)-fixed
    b = min(cap, room(R)) if U else cap
    h = omega(A, b)
    assert h <= cap
    if h <= b:
        return '.'
    C = residual_pairs(m, p, d, Q, 2)
    T = (1 << J)-1
    drop = mask_filter(Q, E, {12})
    for L in masks(B, T):
        counts['residual trials'] += 1
        r = len(L)
        if room(r) >= h:
            continue
        counts['residual'] += 1
        W = T
        for i in L:
            W &= C[i]
        saving = omega(B, r-1, W) < r
        z = room(r, saving)
        if z >= h:
            continue
        counts['final tests'] += 1
        D = allowed(L, drop, len(E))
        assert omega(A, z, D) <= z, (p, d, L)
    return '*'


def run():
    counts.clear()
    for m in range(13, 25):
        base(m)
    for p in range(3, 11):
        print('ear', p, ''.join(branch(p, d) for d in range(1, 8)))
    caps = [limit(s) for s in range(13, 25)]
    assert caps == [39, 44, 49, 54, 63, 70, 76, 81, 85, 88, 90, 91]
    print('bounds', caps)
    print(dict(counts))
    ledger = tuple(counts[k] for k in ('cycles', 'canonical', 'ears', 'residual'))
    assert ledger == (12, 16, 56, 533)
    assert counts['clique calls'] == 741
    print('Inherited profiles', sum(ledger), 'new profiles', 0)


if __name__ == '__main__':
    run()
