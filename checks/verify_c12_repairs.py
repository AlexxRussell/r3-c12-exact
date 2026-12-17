"""Local arithmetic, path and example regressions for C12_THREE_REPAIRS."""
if not __debug__: raise RuntimeError('Run without optimization')

from collections import Counter
from itertools import combinations, product
from math import comb


def losses():
    for exceptions in range(3):
        regular = 6 - exceptions
        assert 2 * exceptions + max(regular, 2) <= 8
    assert 8 + 6 == 4 + 5 * 2 == 14
    costs = [(j + 2) * (6 - j) for j in range(1, 4)]
    assert costs == [15, 16, 15] and min(costs) > 14
    assert 4 + 1 <= 5 and 2 * 6 - 5 == 7
    assert 8 - 2 == 6 and 7 - 2 + 7 - 1 + 1 == 12
    assert comb(14, 2) - (56 - 2 + 1) == 36
    assert comb(14, 2) - (56 - 2) == 37
    assert comb(13, 2) - (56 - 2) == 24 and 36 - 13 == 23
    assert 2 + 2 * 5 + comb(5, 2) == 22 < 24
    print("Residual costs", costs, "and constrained counts passed")


def assignments():
    covered = []
    for sizes in ((8, 1, 1), (8, 2), (8, 1)):
        for roots in product(range(len(sizes)), repeat=len(sizes)):
            if tuple(dict.fromkeys(roots)) != tuple(range(len(set(roots)))):
                continue
            assert max(sum(n for n, r in zip(sizes, roots) if r == i)
                       for i in roots) <= 10
            # Potential faults of the row in bag 1 are its mates and own root.
            holes = sizes[1] - 1 + int(roots[0] != roots[1])
            if holes <= 1:
                covered.append((sizes, roots))
            else:
                assert sizes == (8, 2) and roots == (0, 1) and holes == 2
    assert Counter(s for s, _ in covered) == {(8, 1, 1): 5, (8, 2): 1, (8, 1): 2}
    print("Inherited BASE assignments: 8 one-hole and 1 distinct-root")


def ordinary_choice():
    trials = 0
    types = set()
    for group in (set(range(4)), set(range(5))):
        # Fix the group by renaming. Specials can also lie outside the group.
        for specials in map(set, combinations(range(10), 2)):
            ordinary = group - specials
            assert len(ordinary) >= len(group) - 2
            for k in specials:
                assert len(group - {k}) >= 3
                for a in group - {k}:
                    trials += 1
                    types.add((len(group), len(ordinary), k in group, a in ordinary))
                    options = ordinary - {a, k}
                    assert options
                    for d in options:
                        assert group - {a, d, k}
                        assert k in specials and d not in specials
    assert trials == 729 and len(types) == 12
    print("Ordinary choice raw trials", trials, "canonical types", len(types))


def paths():
    # Each word denotes an actual path shape. Different symbols are fresh.
    words = [
        ("uA1B2Ck", "uD3E4Fk"), ("q1a2bk", "q3c4d5ek"),
        ("ta1de2q", "tlb3c4q"), ("tde1a2q", "tlb3c4q"),
        ("tde1au", "tlA2B3Cu"), ("ta1deu", "tlA2B3Cu"),
        ("tdeu", "tlA1B2C3Du"), ("ta1de2bu", "tlA3Bu"),
        ("ta1b2c", "tlA3B4Dc"),
    ]
    for left, right in words:
        assert left[0] == right[0] and left[-1] == right[-1]
        assert set(left) & set(right) == {left[0], left[-1]}
        assert len(set(left + right)) == len(left) + len(right) - 2 == 12
    print("Schematic path injections", len(words))


def nine_core():
    core = set("pab tdegqr".replace(" ", ""))
    allowed = {i: core - {i} for i in core}
    for small, large in (("ab", "deg"), ("eg", "abt")):
        for i, a in enumerate(small, 1):
            for j, b in enumerate(large, 1):
                assert min(i + j, 3 - i + 4 - j) <= 3
                allowed[a].discard(b)
                allowed[b].discard(a)
    assert len(core) == 9 and sum(map(len, allowed.values())) // 2 <= 30
    assert 56 - 30 - 7 * 3 - (11 - 9) == 3
    forced = {frozenset((a, b)) for a in "abeg" for b in allowed[a]}
    assert all(len(allowed[a]) == 5 for a in "abeg")
    for choice in "td":
        contacts = dict(X="pqrt", Z="pqrd", Y="pqr" + choice)
        edges = forced | {frozenset((w, v)) for w, vs in contacts.items() for v in vs}
        order = "pXtabrYqZdeg"
        assert len(order) == len(set(order)) == 12
        assert set(order) == core | set(contacts)
        assert all(frozenset(e) in edges for e in zip(order, order[1:] + order[:1]))
    assert 15 - 4 - 4 == 7
    print("Nine-core cycle checked for both Y types")


# Inherited B59, equality arithmetic and placement regressions.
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
    losses()
    assignments()
    ordinary_choice()
    paths()
    nine_core()
    b59()
    boundaries()
    print("Inherited charges 9 + 94. New: 12 ordinary types + 9 path shapes + 2 Y types = 23.")
