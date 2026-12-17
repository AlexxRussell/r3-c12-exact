"""Six-tie intersection lemma, gap and closure regressions, and K8 example."""
if not __debug__: raise RuntimeError('Run without optimization')

from itertools import combinations, permutations, product
from math import comb
from functools import lru_cache


def four_gaps():
    # Ordered five labels and five available internal rows, pad to 3 defects.
    seen = set()
    raw = 0
    for holes in combinations(range(25), 3):
        raw += 1
        rows = [31] * 5
        for cell in holes:
            i, j = divmod(cell, 5)
            rows[i] ^= 1 << j
        seen.add(tuple(sorted(rows)))
    checks = 0
    for rows in sorted(seen):
        choices = [{k for k, r in enumerate(rows) if (r >> j) & 3 == 3}
                   for j in range(4)]
        for mask in range(1, 16):
            group = [choices[j] for j in range(4) if (mask >> j) & 1]
            assert len(set().union(*group)) >= len(group)
            checks += 1
    assert (raw, len(seen), checks) == (comb(25, 3), 95, 1425)
    print("Four gaps", raw, "raw,", len(seen), "profiles,", checks, "Hall checks")


def canonical(holes):
    # 0 and 1 are the two dummy neighbours, interchangeable.
    # Other rows are interchangeable, as are all ordinary columns.
    def rename(order):
        return tuple(sorted(sum(1 << k for k, i in enumerate(order) if (i, j) in holes)
                            for j in range(5)))
    return min(rename(a + b) for a in [(0, 1), (1, 0)]
               for b in permutations(range(2, 6)))


def square():
    raw = 0
    seen = set()
    # Presort defects by row, only rename ordinary columns at the last step.
    for holes in combinations(range(30), 3):
        raw += 1
        cells = [divmod(h, 5) for h in holes]
        rows = [sum(1 << j for x, j in cells if x == i) for i in range(6)]
        if rows[:2] != sorted(rows[:2]) or rows[2:] != sorted(rows[2:]):
            continue
        seen.add(canonical(cells))
    for cols in sorted(seen):
        ordinary = [63 ^ c for c in cols]
        for j, c in enumerate(ordinary):
            for i in range(6):
                if c >> i & 1:
                    continue
                deg = int(i < 2) + sum((b >> i) & 1 for b in ordinary)
                assert c.bit_count() + deg >= 7
    assert raw == comb(30, 3)
    print("Dummy square", raw, "raw,", len(seen), "profiles")
    return len(seen)


def split():
    # The K8 example. Test the two component bounds via explicit adjacencies.
    a, b = set(range(8)), set(range(8, 23))
    p, q = set(range(5)), set(range(5, 8))
    h, y = set(range(8, 16)), set(range(16, 23))
    cross = {(i, j) for i in a for j in b}
    red = {(i, j) for i, j in cross if (i in p) == (j in h)}
    blue = (cross - red) | set(combinations(sorted(h), 2))
    assert len(red | blue) == 120 + 28 and not red & blue
    for i, j in red:
        assert (i in p and j in h) or (i in q and j in y)
    for i, j in blue:
        assert {i, j} <= h | q or (i in p and j in y)
    assert max(2*len(p), 2*len(q), len(h | q)) == 11
    print("One K8 lower example")


FOURS = tuple(i for i in range(256) if i.bit_count() == 4)


@lru_cache(None)
def extensions(equal):
    # Each run of as yet equal columns receives ones before zeros.
    return tuple(x for x in FOURS if not (equal & (x >> 1) & ~x))


def sparse_trials(rows, equal, history, cost, work):
    if len(rows) == 6:
        yield rows, cost
        return
    for x in extensions(equal):
        work[len(rows)] += 1
        sig = tuple((a & x).bit_count() for a in rows)
        total = cost + sum(max(0, i - 2) for i in sig)
        if total > 2:
            continue
        if len(rows) >= 2 and min(sig) < history[1][0]:
            continue
        if len(rows) == 2 and sig[0] > sig[1]:
            continue
        if any(sig[:j] < history[j] for j in range(2, len(rows))):
            continue
        yield from sparse_trials(rows + (x,), equal & ~(x ^ (x >> 1)),
                                 history + (sig,), total, work)


@lru_cache(None)
def rename_map(order):
    return tuple(sum(1 << i for i, j in enumerate(order) if c >> j & 1)
                 for c in range(64))


def by_rows(cols):
    # A row invariant fixes the order between blocks, never within a block.
    signatures = [tuple(sorted(c.bit_count() for c in cols if c >> i & 1))
                  for i in range(6)]
    groups = [[i for i, v in enumerate(signatures) if v == key]
              for key in sorted(set(signatures))]
    return min(tuple(sorted(rename_map(sum(parts, ()))[c] for c in cols))
               for parts in product(*(permutations(g) for g in groups)))


def both_key(rows):
    cols = tuple(sum(1 << j for j, a in enumerate(rows) if a >> i & 1)
                 for i in range(8))
    return min(by_rows(cols), by_rows(tuple(c ^ 63 for c in cols)))


def alternating(rows):
    # A path state remembers the unused label bits. Rows keep their indices.
    def step(i, remaining, available):
        if not remaining:
            return bool(rows[i] & rows[0] & available)
        for j in remaining:
            choices = rows[i] & rows[j] & available
            tail = tuple(k for k in remaining if k != j)
            while choices:
                bit = choices & -choices
                if step(j, tail, available ^ bit):
                    return True
                choices ^= bit
        return False
    return step(0, tuple(range(1, 6)), 255)


def ties():
    seen = set()
    trials, profiles, work = [0]*3, [0]*3, [0]*6
    for rows, cost in sparse_trials((), 127, (), 0, work):
        trials[cost] += 1
        key = both_key(rows)
        if key in seen:
            continue
        seen.add(key)
        profiles[cost] += 1
        assert alternating(rows) or alternating(tuple(255 ^ x for x in rows))
    assert trials == [711, 2426, 7657] and profiles == [45, 150, 540]
    print("Tie extension iterations by depth", work)
    print("Raw six-row trials", trials, "canonical profiles", profiles,
          "simultaneous avoiders 0")
    return len(seen)


if __name__ == "__main__":
    four_gaps()
    n = square()
    assert n == 21
    split()
    print("Inherited profiles", 95 + n + 1)
    print("New profiles", ties())
