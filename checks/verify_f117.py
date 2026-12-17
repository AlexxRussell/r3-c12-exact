"""Finite checks for Section 9 (F_{11,7} = S(11,7) - K_3). Run with python3 -B from any directory."""
import sys
from collections import Counter
from itertools import combinations
from math import comb
from time import perf_counter

if not __debug__: raise RuntimeError('Run without optimization')

stats = Counter()


def floor(s):
    q, b = divmod(18 - s, 5)
    return 65 - 15 * q - comb(b + 1, 2)


def floors():
    assert 11 * 7 + comb(11, 2) - 3 == 129
    assert all(floor(s) > comb(s, 2) for s in range(2, 10))
    assert [floor(s) for s in range(10, 19)] == [44, 47, 49, 50, 55, 59, 62, 64, 65]
    for s in (10, 11):
        assert 65 - comb(s, 2) > 18 - s + 1


def positions(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def omega(graph):
    """Exact clique number by branching in reverse greedy colour order."""
    assert all(not row >> i & 1 for i, row in enumerate(graph))
    assert all(graph[j] >> i & 1 for i, row in enumerate(graph) for j in positions(row))
    best = 0

    def visit(available, size):
        nonlocal best
        stats['clique nodes'] += 1
        best = max(best, size)
        if size + available.bit_count() <= best:
            return
        left = available
        order = []
        colour = 0
        while left:
            colour += 1
            free = left
            while free:
                bit = free & -free
                i = bit.bit_length() - 1
                left ^= bit
                free = (free ^ bit) & ~graph[i]
                order.append((i, colour))
        for i, count in reversed(order):
            if size + count <= best:
                break
            visit(available & graph[i], size + 1)
            available ^= 1 << i

    stats['clique calls'] += 1
    visit((1 << len(graph)) - 1, 0)
    return best


def profile(m):
    """Round 6 bare cycle, with one-chord path extension for compatibility."""
    forbidden = set(range(12, m, 2))
    if m % 2:
        forbidden.update((m + 1, m + 2))

    def allowed(i, j, length):
        d = abs(i - j)
        return length + d not in forbidden and length + m - d not in forbidden

    pairs = list(combinations(range(m), 2))
    stats['cycle pairs'] += len(pairs)
    cycle = [(1 << ((i - 1) % m)) | (1 << ((i + 1) % m)) for i in range(m)]
    chords = [(i, j) for i, j in pairs if not cycle[i] >> j & 1 and allowed(i, j, 1)]
    graph = []
    for k, (i, j) in enumerate(chords):
        extended = cycle[:]
        extended[i] |= 1 << j
        extended[j] |= 1 << i
        bad = [0] * m
        for start in range(m):
            stack = [(start, 1 << start)]
            while stack:
                v, mask = stack.pop()
                stats['path prefixes'] += 1
                if mask.bit_count() in forbidden:
                    bad[start] |= 1 << v
                for w in positions(extended[v] & ~mask):
                    stack.append((w, mask | (1 << w)))
        stats['ordered chord pairs'] += len(chords) - 1
        graph.append(sum(1 << l for l, (x, y) in enumerate(chords)
                         if l != k and not bad[x] >> y & 1))
    h = m + omega(graph)
    single = [0] * m
    joint = [1 << i for i in range(m)]
    for i, j in pairs:
        for length, adjacency in ((2, single), (3, joint)):
            if allowed(i, j, length):
                adjacency[i] |= 1 << j
                adjacency[j] |= 1 << i
    both = [x | (y << m) for x, y in zip(single, joint)]
    both += [(x << m) | y for x, y in zip(single, joint)]
    return h, omega(single), omega(both)


def long_blocks():
    expected = [(39, 5, 5), (37, 6, 8), (45, 5, 5),
                (30, 4, 8), (51, 5, 5), (30, 4, 8)]
    caps = {}
    for m in range(13, 19):
        h, r, j = profile(m)
        assert (h, r, j) == expected[m - 13]
        for s in range(m, 19):
            q = s - m
            assert 0 <= j <= 2 * r
            cap = h + r * q + (0 if 2 * r - j >= q - 1 else comb(q, 2))
            assert cap < floor(s), (m, s, cap, floor(s))
            caps[s] = max(caps.get(s, 0), cap)
            stats['cycle sums'] += 1
    assert list(caps.values()) == [39, 44, 49, 54, 59, 64]
    print("Long caps by order", caps)


def port_bounds(s):
    """Section 6. Count a sole edge, a larger star or multiple edges."""
    t = 18 - s
    loss = 5 * s - 15 - floor(s)
    assert loss == (0, 0, 1, 3, 6, 10)[s - 13]
    # A larger star with a second component would cost at least 9+5.
    assert loss < 9 + 5
    edges = max(1, loss // 3, loss // 5)
    largest = max(2, 1 + loss // 3)
    touched = max(largest, 2 * (loss // 5))
    assert edges == (1, 1, 1, 1, 2, 3)[s - 13]
    assert largest == touched == (2, 2, 2, 2, 3, 4)[s - 13]
    if s == 13:
        assert largest + t <= 7 and 13 - touched - (t + 1) >= 5
    else:
        assert largest + t <= 6 and 13 - touched - 2 * t >= 3
    if s <= 14:
        # Exactly one bag with at most one missing pair, including the root.
        assert 65 - (5 * s - 14) == comb(t + 1, 2) - 1 > comb(t, 2) + 1
        assert comb(3, 2) > 1
        assert t - 1 <= 4 and edges <= 1 and 5 + 4 >= 7
    else:
        assert (t + 1) ** 2 // 4 + edges <= 5
    stats['port rows'] += 1


def eight_core(s):
    """Section 8. Exclude long ears and check every admissible shortage."""
    assert 28 + 12 + 3 * (s - 11) < floor(s)
    slack = 4 * s - 4 - floor(s)
    assert slack == (0 if s == 17 else 3)
    for m in range(slack + 1):
        shortage = slack - m
        assert shortage < 4 and shortage < 2 * (8 - 5)
        assert s - 8 - 2 - shortage >= 5  # full singletons with an edge
        assert s - 8 - shortage >= 7     # full lists when independent
        if m == 3:
            assert s == 18 and shortage == 0 and floor(s) == 65
        stats['eight-core shortages'] += 1


def core_bounds(s):
    """Sections 7 and 8. Every surviving core size has its own argument."""
    d = 4 * s - floor(s)
    assert d == (2, 1, 1, 2, 4, 7)[s - 13]
    assert 4 * s - 10 < floor(s) and 4 * 6 - d > comb(6, 2)
    reached = []
    for f in range(7, 12):
        stats['core sizes'] += 1
        cap = 28 if f == 8 and s >= 17 else min(comb(f, 2), 5 * f - 14)
        if 4 * f - d > cap:
            continue
        reached.append(f)
        if f == 11:
            assert cap == 41 and cap + 3 * (s - f) - 1 < floor(s)
        elif f == 10:
            assert 33 <= 4 * f - d and cap == 36
            assert comb(10, 2) - 33 == 12
            full = floor(s) - cap - 3 * (s - f)
            assert full == (7 if s == 17 else 5)
            assert full > 11 - f
            reduced = comb(10, 2) - 3 * 2 * 2
            assert reduced == 33
            if s == 17:
                assert reduced + 4 * (s - f) < floor(s)
            else:
                assert reduced + 4 * (s - f) == floor(s) and s - 11 >= 6
        elif f == 9:
            assert s == 18 and cap == 31
            assert 27 + 4 < 65 - cap and 8 + 3 * 7 < 65 - cap
            assert 65 - cap - 3 * 9 == 7
            missing = {(i, j) for i in 'ab' for j in 'deg'}
            missing |= {(i, j) for i in 'abt' for j in 'eg'}
            assert len(missing) == 8 and comb(9, 2) - len(missing) + 4 * 9 < 65
        elif f == 8:
            eight_core(s)
        else:
            assert f == 7 and s == 18 and comb(7, 2) + 4 * 11 == floor(s)
    assert reached == {17: [8, 10, 11], 18: [7, 8, 9, 10, 11]}.get(s, [])


def short_blocks():
    """Sections 4 to 8. Zero denotes an empty degree-five deletion remainder."""
    for s in range(12, 19):
        caps = {0: 5 * s - 15}
        for j in range(7, 11):
            caps[j] = comb(j, 2) + (12 - j) * (s - j)
        stats['clique columns'] += len(caps)
        live = [j for j, cap in caps.items() if cap >= floor(s)]
        if s == 12:
            assert live == [10] and 65 - caps[10] == comb(6, 2) + 1
        else:
            if s == 13:
                assert live == [0, 7, 10]
                assert 65 - caps[10] == 14 > comb(5, 2) + 1
            else:
                assert live == ([0, 7] if s <= 16 else [0, 7, 8])
            port_bounds(s)
            core_bounds(s)


if __name__ == "__main__":
    start = perf_counter()
    floors()
    long_blocks()
    short_blocks()
    new = 17 + sum(stats[key] for key in ('cycle sums', 'clique columns',
                                          'port rows', 'core sizes',
                                          'eight-core shortages'))
    assert new == 114 and stats['clique calls'] == 18
    print(f"New charges {new}, replayed bare cycles 6")
    print(dict(stats))
    print(f"Elapsed {perf_counter() - start:.4f} s")
