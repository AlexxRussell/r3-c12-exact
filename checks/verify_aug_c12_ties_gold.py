if not __debug__:
    raise RuntimeError('Run without optimization')

from functools import lru_cache
from itertools import combinations, permutations, product
from collections import Counter

F = tuple(x for x in range(256) if x.bit_count()==4)


@lru_cache(None)
def core(a,b,c):
    for t in F:
        x,y,z = t^a, t^b, t^c
        if max(x.bit_count(), y.bit_count(), z.bit_count())<=2 and not (x&y or y&z or z&x):
            return True
    return False


@lru_cache(None)
def perm(order):
    return tuple(sum(1<<i for i,j in enumerate(order) if x>>j&1)
                 for x in range(1<<len(order)))


def canonical(rows):
    n = len(rows)
    cols = tuple(sum(1<<i for i,r in enumerate(rows) if r>>j&1) for j in range(8))
    def one(c):
        sig = [tuple(sorted(x.bit_count() for x in c if x>>i&1)) for i in range(n)]
        groups = [tuple(i for i,v in enumerate(sig) if v==s) for s in sorted(set(sig))]
        return min(tuple(sorted(perm(sum(p,()))[x] for x in c))
                   for p in product(*(permutations(g) for g in groups)))
    return min(one(cols), one(tuple(x ^ ((1<<n)-1) for x in cols)))


def target(rows):
    n=len(set(rows))
    d=tuple(sorted(sum((x&y).bit_count()==3 for y in rows) for x in rows))
    if (n==4 or n==5 and d==(0,0,0,2,2,2)
            or n==6 and (d[-1]<=1 or d==(0,1,1,2,2,2))):
        return n,sum(d)//2


def extend(families, expected):
    dest={}
    stats=Counter()
    for rows in families:
        eq=127
        for x in rows:
            eq &= ~(x ^ (x>>1))
        for a in F:
            stats['raw']+=1
            if eq & (a>>1) & ~a:
                continue
            stats['sorted']+=1
            if any(core(x,y,a) for x,y in combinations(rows,2)):
                continue
            stats['no core']+=1
            v=rows+(a,)
            if len(v)==6 and not target(v):
                continue
            stats['trials']+=1
            dest.setdefault(canonical(v),v)
    counts = tuple(stats[key] for key in ('raw', 'sorted', 'no core', 'trials'))
    assert counts + (len(dest),) == expected
    print(stats,len(dest))
    return list(dest.values())


def alt(rows):
    def path(i,remainder,free):
        if not remainder:
            return bool(rows[i]&rows[0]&free)
        for j in remainder:
            labels=rows[i]&rows[j]&free
            while labels:
                pick=labels&-labels
                if path(j,remainder-{j},free^pick):
                    return True
                labels^=pick
        return False
    return path(0,set(range(1,6)),255)


def supporting_triples():
    # The only orbit search. The last column counts retained representatives.
    counts = (
        (70, 1, 1, 1, 1),
        (70, 5, 5, 5, 5),
        (350, 57, 49, 49, 12),
        (840, 278, 193, 193, 51),
        (3570, 1779, 854, 854, 144),
        (10080, 6403, 2115, 1305, 236),
    )
    fam = [()]
    for expected in counts:
        fam = extend(fam, expected)
    actual = Counter(target(r) for r in fam)
    assert actual == {(6, 4): 81, (6, 2): 52, (5, 3): 33, (6, 3): 27,
                      (4, 0): 21, (4, 1): 13, (6, 1): 6, (6, 0): 3}
    old = 0
    results = Counter()
    for r in fam:
        # Accounting on the retained set only. No rejection by this statistic.
        cost = sum(max(0, (a & b).bit_count() - 2) for a, b in combinations(r, 2))
        old += cost <= 2
        results[alt(r), alt(tuple(x ^ 255 for x in r))] += 1
    assert (len(fam), old) == (236, 61)
    assert results == {(True, True): 236}
    print("Patterns", sorted(actual.items()))
    print("Completed", len(fam), "overlap", old, "new", len(fam) - old)
    print("Both colours", results[True, True], "simultaneous avoiders", results[False, False])


def three_gaps():
    # Each entry specifies the sole miss of one label, with -1 for no miss.
    # Fix the path 0 to 6. Test all minimizing choices in both orders.
    checked = choices = 0
    both_interior = coincident_end = False
    for miss in product(range(-1, 10), repeat=3):
        loss = [miss.count(i) for i in range(10)]
        if max(loss) > 2:
            continue
        checked += 1
        smallest = sorted(loss[7:])[:2]
        found = False
        for x, y in permutations(range(7, 10), 2):
            if sorted([loss[x], loss[y]]) != smallest:
                continue
            assert max(loss[x], loss[y]) <= 1
            if sum(loss[7:]) <= 1:
                assert loss[x] == loss[y] == 0
            gaps = ((0, x), (x, y), (y, 6))
            lists = [{a for a in range(3) if miss[a] not in edge} for edge in gaps]
            for size in (1, 2, 3):
                for sub in combinations(lists, size):
                    assert len(set.union(*sub)) >= size
            assert any(all(miss[a] not in gap for a, gap in zip(order, gaps))
                       for order in permutations(range(3)))
            both_interior |= loss[x] == loss[y] == 1
            coincident_end |= 2 in (loss[0], loss[6])
            choices += 1
            found = True
        assert found
    assert checked == 11**3 - 10 == 1321 and choices == 4974
    assert both_interior and coincident_end
    print("Hall assignments", checked, "ordered minimizing choices", choices)


def arithmetic():
    # Local bounds only. No row family or forest is generated here.
    for n in range(10, 16):
        for dp in range(6, n + 1):
            for dq in range(n - 3, n + 1):
                assert (dp - 1) + (dq - 1) - (n - 3) >= 4
                assert 2 * (dp + dq - n) - (15 - n) > 0
            if 4 + dp <= n - 4:  # Pairwise disjoint support and neighbourhoods
                assert dp - 1 >= 3
                assert 2 * (dp + 4 + dp - n) - (15 - n) >= 17 - n > 0
        for j, supports in ((2, (3, 4)), (3, (4, 5, 6)), (4, (6, 7, 8))):
            k = 4 + j
            assert 2*k - (2*j - 4) == k + 4 + (4 - j) == 12
            for v in supports:
                saturated = 2*j - v
                assert 0 <= saturated <= 2
                # Ordinary pool, or pool reduced by omitting a common double.
                for omit in (0, 1):
                    assert n - omit >= k
                    good = (n - omit) - (3 - omit)
                    assert good >= 7
                    for used in range(v, min(k, v + 2) + 1):
                        assert k - used - max(0, good - used) <= int(k == 8)
                # Both common doubles prescribed. Exclude up to two S rows
                # and the complementary double when counting preferred fillers.
                for excluded_s, d3 in product(range(3), range(2)):
                    if excluded_s + d3 > n - v:
                        continue  # Only fresh rows can be excluded.
                    preferred = n - v - excluded_s - d3
                    if preferred < k - v:
                        assert (n, k, v) in ((10, 8, 6), (10, 8, 7))
                        assert (excluded_s, d3) == (2, 1)
                        assert preferred + 1 == k - v
                if j == 3:
                    continue  # The pair is chosen jointly with the p-pair.
                for defects in range(3, (n - 4 if j == 2 else 5) + 1):
                    assert n - defects - saturated >= 3
                    if v == k:
                        assert v - defects - saturated >= 3
                    elif v == k - 1:
                        assert v - defects - saturated >= 1
                    else:
                        assert v + 2 <= k
    for support in (3, 4):
        assert 4 - (4 - support) >= 3  # Unsaturated a-neighbours
        assert 6 - 2 >= 4  # Unsaturated p-neighbours after adding the a-pair
        assert support + 2 + 2 - int(support == 4) <= 7  # At least one reuse at four
    for m in (5, 6, 7):
        assert 10 - m - 2 // (m - 4) >= 3
    for m in (9, 10):
        cap = 11 if m == 9 else 13
        pairs = m * (m - 1) // 2
        assert 8 * pairs // 28 <= cap
        assert 2 * (pairs - 2 - cap) > 5 * m


# Fixed incidence tests use four bits of omissions, one quartet at a time.
# Rows 0, 1, 2 play the role of S. No cycle search uses these fixtures.
LIGHT = (0, 0, 0, 3, 3, 12, 0, 0, 0, 0)
SINGLE = (1, 2, 4, 3, 5, 9, 1, 0, 0, 0)
SEPARATE = (1, 2, 4, 6, 9, 1, 1, 1, 0, 0)
SHARED = (1, 4, 8, 3, 3, 12, 0, 0, 0, 0)
TWO = (1, 2, 4, 3, 3, 12, 0, 0, 0, 0)
BITS = (1, 2, 4, 8)


def omissions(rows):
    assert 10 <= len(rows) <= 15 and all(0 <= r < 16 and r.bit_count() <= 2 for r in rows)
    assert all(r.bit_count() <= 1 for r in rows[:3])
    assert sum(r.bit_count() == 2 for r in rows) <= 3
    counts = {b: sum(bool(r & b) for r in rows) for b in BITS}
    repeats = []
    for b in BITS:
        assert sum(bool(r & b) for r in rows[:3]) <= 1
        outside = {i for i in range(3, len(rows)) if rows[i] & b}
        if len(outside) > 1:
            repeats.append(outside)
    if len(repeats) >= 2:
        assert len(repeats) == 2 and repeats[0] == repeats[1] and len(repeats[0]) == 2
    return counts


def blocks(j, support):
    # One path and disjoint links, with the specified indexed support.
    v = len(support)
    first = 2*j - v + 2
    paths = [support[:first]] + [support[i:i+2] for i in range(first, v, 2)]
    assert all(len(path) >= 2 for path in paths)
    assert len(set(support)) == v and sum(len(p)-1 for p in paths) == j
    return paths


def extend_pair(paths, neighbours, k, start=None):
    # The first and last members of each path are unsaturated. Isolates
    # have their own component. Prefer support vertices to minimize new ends.
    support = set().union(*paths)
    owner = {i: c for c, path in enumerate(paths) for i in (path[0], path[-1])}
    for i in neighbours - support:
        owner[i] = len(paths) + i
    free = sorted(neighbours & owner.keys(), key=lambda i: (i not in support, i))
    assert len(free) >= 3
    a = free[0] if start is None else start
    assert a in free
    b = next(i for i in free if owner[i] != owner[a])
    assert len(support | {a, b}) <= k
    return a, b


def check_fills(rows, paths, selected, a, coverage):
    # Simulate individual fills with actual row degrees including dummy
    # incidences. No dummy or reserved heavy column is ever filled.
    k = len(selected)
    dummy = Counter()
    for path in paths:
        for u, v in zip(path, path[1:]):
            dummy[u] += 1
            dummy[v] += 1
    assert sum(dummy.values()) == 2 * (k - 4) and max(dummy.values()) <= 2
    assert dummy.keys() <= selected <= set(range(len(rows)))
    left = {i: rows[i] for i in selected}
    ordinary = [b for b in BITS if b != a]

    def degree(i):
        return 4 - left[i].bit_count() + dummy[i]

    def holes(b):
        return [i for i in sorted(selected) if left[i] & b]

    def fill(i, b, rmin, cmin):
        column = k - len(holes(b))
        assert b in ordinary and left[i] & b
        assert degree(i) >= rmin and column >= cmin
        assert degree(i) + column >= k + 1
        left[i] ^= b

    high = [b for b in ordinary if len(holes(b)) == 3]
    if high:
        assert rows == TWO
        for b in high:
            i, = [i for i in holes(b) if i in range(3)]
            assert dummy[i] >= 1
            fill(i, b, 4, k - 3)
        if len(high) == 2:
            coverage.add(("both support fills", k))
    assert all(len(holes(b)) <= 2 for b in ordinary)
    exceptional = [i for i in sorted(selected) if degree(i) == 2]
    assert all(degree(i) >= 2 for i in selected)
    assert all(not dummy[i] for i in exceptional)
    assert len(exceptional) <= 1 + int(bool(a))
    assert all(sum(bool(left[i] & b) for i in exceptional) <= 1 for b in ordinary)
    for b in ordinary:
        for i in holes(b):
            if i not in exceptional:
                fill(i, b, 3, k - 2)
    for b in ordinary:
        for i in holes(b):
            assert i in exceptional
            fill(i, b, 2, k - 1)
    assert all(left[i] == rows[i] & a for i in selected)


def quartet_checks():
    coverage = set()
    tested = set()
    indices = set(range(10))

    def run(rows, j, support, start=None):
        counts = omissions(rows)
        heavy = [b for b in BITS if counts[b] >= 3]
        k, v = 4 + j, len(support)
        tested.add((k, v, len(heavy)))
        paths = blocks(j, support)
        selected = set(support)
        available = indices - selected
        good = {i for i in indices if rows[i].bit_count() <= 1}
        a = 0
        if len(heavy) == 1:
            a, = heavy
            assert a == 1
            neighbours = {i for i in indices if not rows[i] & a}
            assert len(neighbours) >= (4 if j == 2 else 5)
            pair = set(extend_pair(paths, neighbours, k, start))
            assert len(pair) == 2 and pair <= neighbours
            extra = pair - selected
            if extra - good:
                coverage.add(("extra double", k, rows))
            selected.update(extra)
            available -= extra
        if len(heavy) == 2:
            assert rows == TWO and heavy == [1, 2]
            omit = {3, 4} - selected
            if omit:
                available.remove(min(omit))
                assert len(good) >= 7
                coverage.add(("omit", k))
            else:
                preferred = (available & good) - {0, 1}
                if len(preferred) < k - v:
                    assert k == 8 and v in (6, 7)
                    assert available - preferred == {0, 1, 5}
                    assert len(preferred) == k - v - 1
                    coverage.add(("shortage", v))
                available -= {0, 1}
        fillers = sorted(available, key=lambda i: (i not in good, i))[:k-len(selected)]
        doubles = set(fillers) - good
        assert len(doubles) <= int(k == 8)
        if doubles:
            coverage.add(("double filler", v, len(heavy)))
        selected.update(fillers)
        assert len(selected) == k
        check_fills(rows, paths, selected, a, coverage)

    for j, sizes in ((2, (3, 4)), (3, (4, 5, 6)), (4, (6, 7, 8))):
        for v in sizes:
            plain = (0, 1, 2, 6, 7, 8, 9, 3)[:v]
            for rows in (LIGHT, SINGLE, SEPARATE, SHARED, TWO):
                run(rows, j, plain)
            run(TWO, j, (3, 4, 0, 1, 2, 6, 7, 8)[:v])
            run(TWO, j, (3, 4, 2, 6, 7, 8, 9, 5)[:v])
            if v < j + 4:
                run(SEPARATE, j, plain, start=3)
                run(SHARED, j, plain, start=5)
            assert all((j + 4, v, t) in tested for t in (0, 1, 2))
        for kind in ("both support fills", "omit"):
            assert (kind, j + 4) in coverage
        for rows in (SEPARATE, SHARED):
            assert ("extra double", j + 4, rows) in coverage
    for v in (6, 7):
        assert ("shortage", v) in coverage
        for t in (0, 1, 2):
            assert ("double filler", v, t) in coverage

    # Deliberately retain a second exceptional row to test the stronger
    # disjointness bound even when the good-first policy could avoid it.
    for rows, extra, filler in ((SEPARATE, 3, 4), (SHARED, 5, 3)):
        paths = blocks(4, (0, 1, 2, 6, 7, 8))
        neighbours = {i for i in indices if not rows[i] & 1}
        assert omissions(rows)[1] >= 3
        assert rows[extra].bit_count() == rows[filler].bit_count() == 2
        assert not rows[extra] & rows[filler] & 14
        pair = extend_pair(paths, neighbours, 7, start=extra)
        assert pair[1] in set().union(*paths)
        check_fills(rows, paths, set().union(*paths, pair, [filler]), 1, coverage)
    assert omissions(SHARED)[2] == 2 and SHARED[3] == SHARED[4] == 3
    print("Square support sizes by regime", len(tested),
          "shortages at v = 6, 7, both support fills and both repeat cases passed")


def weak_minimum():
    # Exactly four a-neighbours. Test a double end and genuine extensions
    # in the six- and seven-row squares with preassigned p-pairs.
    rows = (1, 4, 8, 6, 9, 1, 1, 1, 1, 0)
    assert omissions(rows) == {1: 6, 2: 1, 4: 2, 8: 2}
    N = {1, 2, 3, 9}
    assert N == {i for i, r in enumerate(rows) if not r & 1}
    P = {0, 4, 5, 6, 7, 8}
    other = {0, 3, 8, 9, 10, 11}
    samples = (
        # Two supplied pairs, then two actual links with a separate p-pair.
        ([(4, 1, 5)], None, (3, 9), P),
        ([(0, 4), (5, 6)], None, (3, 9), P),
        ([(0, 1, 4)], (5, 6), (3, 9), P),
        ([(0, 4), (5, 6)], (0, 7), (3, 9), P),
        ([(2, 4), (5, 6)], (0, 7), (2, 3), P),
        # Both neighbourhoods avoid the matching. Use a common end off it.
        ([(4, 5), (6, 7)], (9, 0), (3, 9), other),
    )
    for paths, ppair, apair, p_neighbours in samples:
        k = 7 if ppair else 6
        pool = rows + (1, 1) if p_neighbours == other else rows
        assert len(p_neighbours) == 6 and len(p_neighbours & {0, 1, 2}) == 1
        assert p_neighbours <= set(range(len(pool)))
        assert omissions(pool)[1] == len(pool) - 4
        assert {i for i, r in enumerate(pool) if not r & 1} == N
        # Replay components independently of the pair selection routine.
        components = [set(path) for path in paths]
        deg = Counter()
        for path in paths:
            for i, h in zip(path, path[1:]):
                deg.update((i, h))
        for pair, source in ((apair, N), (ppair, p_neighbours)):
            if pair is None:
                continue
            assert len(set(pair)) == 2 and set(pair) <= source
            assert all(deg[i] <= 1 for i in pair)
            assert all(not set(pair) <= c for c in components)
            merged = set(pair)
            for c in components[:]:
                if c.intersection(pair):
                    merged.update(c)
                    components.remove(c)
            components.append(merged)
            deg.update(pair)
        selected = set(deg)
        assert len(selected) <= k and max(deg.values()) <= 2
        for i, defects in enumerate(pool):
            if len(selected) < k and defects.bit_count() <= 1:
                selected.add(i)
        assert len(selected) == k
        prescribed = paths + ([ppair] if ppair else [])
        check_fills(pool, prescribed, selected, 1, set())
    print("Minimum four, six- and seven-row fills passed")


def local_regressions():
    T, p, V, w = 15, 1, 240, 16

    def audit(rows, support, expected, strict):
        assert len(rows) == 15
        red = sum(r.bit_count() >= 5 for r in rows)
        blue = sum(r.bit_count() <= 3 for r in rows)
        assert (red, blue, 15 - red - blue) == strict
        assert len(set(support)) == 3 and all(rows[i].bit_count() == 4 for i in support)
        diff = [T ^ rows[i] for i in support]
        assert all(d.bit_count() <= 2 for d in diff)
        assert all(not x & y for x, y in combinations(diff, 2))

        def score(t):
            return sum(max(0, 4 - (t ^ r).bit_count()) for r in rows)

        assert score(T) == max(map(score, F)) == expected
        X = [T & ~r for r in rows]
        Y = [V & r for r in rows]
        M = {i for i in range(15) if max(X[i].bit_count(), Y[i].bit_count()) <= 2}
        D = {i for i in range(15) if min(X[i].bit_count(), Y[i].bit_count()) >= 3}
        return X, Y, M, D

    rows = [14, 43, 71, 29, 31, 158, 30, 14, 14, 14, 240, 240, 240, 240, 240]
    X, Y, M, D = audit(rows, (1, 2, 3), 24, (2, 4, 9))
    assert M == set(range(10)) and D == set(range(10, 15))
    assert [sum(bool(X[i] & b) for i in M) for b in BITS] == [6, 1, 1, 1]
    assert [sum(bool(Y[i] & (16*b)) for i in M) for b in BITS] == [4, 1, 1, 1]
    assert all(sum(bool(X[i] & b) for i in M - {1, 2, 3}) <= 1 for b in (2, 4, 8))
    assert all(sum(bool(Y[i] & b) for i in M - {1, 2, 3}) <= 1 for b in (32, 64, 128))
    assert [i for i, r in enumerate(rows) if ((V | p) & ~r).bit_count() >= 4] == [0, 6, 7, 8, 9]
    assert all(((V | p) & ~rows[i]).bit_count() == 3 for i in (1, 2, 3, 4, 5))
    assert sum(bool(X[i] & p) for i in M) >= 6
    assert min(sum(not (Y[i] & (16*b)) for i in M) for b in BITS) == 6

    # Fixed witnesses show the failure is local to the old selection rule.
    for flip, order, labels in (
        (0, (1, 10, 2, 4, 3, 0), (32, 64, 1, 16, 4, 2)),
        (255, (1, 10, 2, 0, 7, 8), (4, 8, 128, 16, 32, 64)),
    ):
        assert len(set(order)) == len(set(labels)) == 6
        for i, j, b in zip(order, order[1:] + order[:1], labels):
            assert b.bit_count() == 1 and b & (rows[i] ^ flip) & (rows[j] ^ flip)

    rows = [T]*9 + [V]*5 + [V ^ w]
    X, Y, M, D = audit(rows, (0, 1, 2), 36, (0, 1, 14))
    assert M == set(range(9)) and D == set(range(9, 15))
    assert all(X[i] == T for i in D) and {i for i in D if not Y[i] & w} == {14}
    assert sum(bool(Y[i] & w) for i in D) == 5
    assert all(not X[i] and not Y[i] for i in M)
    # Red components are confined to T or V. Blue has at most one
    # row touching both quartets, so a simple cycle cannot cross either.
    for colour in (rows, [r ^ 255 for r in rows]):
        assert sum(bool(r & T) and bool(r & V) for r in colour) <= 1
    print("Local regressions passed, five qualifying rows and five red w-neighbours")


if __name__ == '__main__':
    supporting_triples()
    three_gaps()
    arithmetic()
    quartet_checks()
    weak_minimum()
    local_regressions()
