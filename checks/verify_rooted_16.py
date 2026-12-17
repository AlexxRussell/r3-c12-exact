"""Arithmetic and witness regressions only. No universal search."""
if not __debug__:
    raise RuntimeError("Assertions required, run without -O or -OO")

from collections import Counter
from itertools import combinations
from math import comb


def graph(n):
    return {v: set() for v in range(n)}


def join(g, left, right):
    for u in left:
        for v in right:
            if u != v:
                g[u].add(v)
                g[v].add(u)


def edges(g, subset):
    return {p for p in combinations(sorted(subset), 2) if p[1] in g[p[0]]}


def cycle(g, order):
    assert len(order) == len(set(order)) == 11
    assert all(y in g[x] for x, y in zip(order, order[1:] + order[:1]))


def b59():
    g = graph(16)
    hubs, extras = set(range(1, 6)), {14, 15}
    leaves = set(g) - hubs - extras
    assert leaves == {0, 6, 7, 8, 9, 10, 11, 12, 13}
    join(g, hubs, hubs | leaves)
    join(g, extras, {1, 6})
    assert len(edges(g, g)) == 59
    assert all(g[x] == {1, 6} for x in extras)
    assert edges(g, leaves | extras) == {(6, 14), (6, 15)}
    # Both extras force the 4-cycle, otherwise at most one nonhub edge.
    assert max(4, 2 * len(hubs) + 1) == 11
    cycle(g, [1, 14, 6, 2, 7, 3, 8, 4, 9, 5, 0])
    orbits = [{1}, hubs - {1}, {6}, leaves - {6}, extras]
    assert len({len(g[min(o)]) for o in orbits}) == 5
    for orbit in orbits:
        assert len({frozenset(g[x] | {x}) for x in orbit}) == 1 or len(
            {frozenset(g[x]) for x in orbit}) == 1
        for root in sorted(orbit):
            pool = set(g) - {root}
            reached = {min(pool)}
            for _ in range(len(pool)):
                reached |= set().union(*(g[x] for x in reached)) & pool
            assert reached == pool
            sparse = (leaves | extras) - ({6} if root in hubs else {root})
            assert sparse <= pool and len(sparse) == 10
            assert edges(g, sparse) <= {(6, 14), (6, 15)}
            if root == min(orbit):
                print("B59 root", root, "witness", sorted(sparse))
    pool = set(g) - {0}
    worst = max(len(pool - g[x] - {x}) for x in hubs)
    assert worst == 2 and 9 - worst == 7
    assert len(pool - hubs) == 10 and len(edges(g, pool - hubs)) == 2
    for a, b in [(9, 3), (7, 4)]:
        assert worst < min(a, b) and len(pool - hubs) < a + b
    print("B59 root 0 unique minimum 2, neither cut possible")


def shape(s, tag):
    g = graph(s)
    ports = set(range(4 if tag == "K" else 5))
    rest = set(g) - ports
    join(g, ports, g)
    if tag == "K":
        join(g, range(4, 8), range(4, 8))
        assert len(edges(g, g)) == 4 * s - 4
        # A cycle using t ports has at most t-1 twins if using a clique nonport.
        assert max(4, 2 * len(ports), 2 * len(ports) - 1 + 4) == 11
        cycle(g, [0, 8, 1, 9, 2, 10, 3, 4, 5, 6, 7])
        independent = set(range(8, s)) | {4}
        # Universal ports and the nonport clique bound independence above.
        assert len(independent) == s - 8 + 1
    elif tag == "P":
        join(g, [5], [6])
        join(g, [7], [8])
        independent = rest - {5, 7}
    else:
        join(g, [5], range(6, 5 + tag))
        independent = rest - ({5} if tag else set())
    assert not edges(g, independent)
    assert len(independent) >= (17 if s == 24 else 10 if tag == "K" else 11)
    return g, rest


def placement(g, rest, tag, root):
    bag = set(range(17, 24))
    h = graph(24)
    for v in g:
        h[v].update(g[v])
    join(h, bag, bag | {root})
    if tag == "K":
        kept = rest - {root if root in rest else 4}
        eight = set(sorted(kept & set(range(8, 17)))[:8])
        groups = [eight, bag, kept - eight]
    else:
        defect = set(range(5, 5 + tag))
        if root in defect:
            kept = rest - {root}
            assert len(edges(h, kept)) <= 1
            first = bag
        else:
            first = bag | ({root} & rest)
            kept = rest - first
        four = set(sorted(kept)[:4])
        assert defect - {root} <= four
        groups = [first, kept - four, four]
    sizes = tuple(sorted(map(len, groups), reverse=True))
    assert sizes in ((8, 7, 4), (7, 7, 4))
    for x, y in combinations(groups, 2):
        assert not x & y and all(not h[v] & y for v in x)
    return sizes


def boundaries():
    counts = Counter()
    assert max(2 * 16 + 25, 4 * 16 - 4) == 60
    assert 65 - 56 == 9 < 2 * 5 and 65 - 61 < 3 * 2
    for s, floor, caps in [(17, 64, (59, 60, 64, 71)), (24, 92, (73, 81, 92, 106))]:
        assert tuple(comb(12-a, 2) + a*(s-12+a) for a in range(2, 6)) == caps
        assert max(caps[0], caps[2]) == floor == 92 - comb(25-s, 2)
        deficit = 5*s - 15 - floor
        assert deficit == (6 if s == 17 else 13)
        assert deficit < min(3*5, 5+3*3)
        tags = [0, 2, *range(3, 2 + deficit//3), "K"]
        if deficit >= 10:
            tags.append("P")
        assert len(tags) == (4 if s == 17 else 7)
        for tag in tags:
            g, rest = shape(s, tag)
            if s == 17:
                for root in range(s):
                    counts[placement(g, rest, tag, root)] += 1
            else:
                counts["independent"] += 1
    assert counts == {(8, 7, 4): 63, (7, 7, 4): 5, "independent": 7}
    print("Boundary placements", dict(counts))


if __name__ == "__main__":
    b59()
    boundaries()
    print("16 rooted B59 + 68 rooted s=17 + 7 unrooted s=24 = 91 graph profiles")
    print("3 arithmetic rows, conservative charge 94")

