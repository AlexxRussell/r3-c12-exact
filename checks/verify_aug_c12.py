"""Gap and closure regressions for the strict-majority reduction."""
if not __debug__:
    raise RuntimeError("Assertions required, run without -O or -OO")

from itertools import combinations
from math import comb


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
    from itertools import permutations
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


if __name__ == "__main__":
    four_gaps()
    n = square()
    split()
    print("Total distinct profiles", 95 + n + 1)

