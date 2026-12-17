"""Small path, incidence and threshold checks for the rooted cases."""
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def feasible(blocks, missing):
    for order in permutations(blocks[1:]):
        for flips in product(*[range(1+(len(b)>1)) for b in order]):
            cycle = (blocks[0],)+tuple(b[::-1] if f else b for b, f in zip(order, flips))
            gaps = [{b[-1], c[0]} for b, c in zip(cycle, cycle[1:]+cycle[:1])]
            if any(all(gaps[i].isdisjoint(missing[j]) for i, j in enumerate(p))
                   for p in permutations(range(4))):
                return True
    return False


def forest():
    counts = []
    for n in (6, 7):
        reps = set()
        for p in combinations_with_replacement(range(n), 3):
            for pair in combinations(range(n), 2):
                d = tuple(p.count(i) + (i in pair) for i in range(n))
                if max(d)>2:
                    continue
                reps.add((tuple(sorted(d[i] for i in pair)),
                          tuple(sorted(d[i] for i in range(n) if i not in pair))))
        count = 0
        for left, right in reps:
            v = [i for i,d in enumerate(left+right) for _ in range(d-(i<2))]
            missing = [{i} for i in v]+[{0, 1}]
            for sizes in combinations_with_replacement(range(1, 6), 4):
                if sum(sizes)!=n:
                    continue
                slots = {}
                for order in permutations(range(n)):
                    blocks = []
                    a = 0
                    for k in sizes:
                        b = order[a:a+k]
                        a += k
                        blocks.append(b)
                    def sig(x):
                        return tuple(i for i,b in enumerate(missing) if x in b)
                    types = sorted(tuple(sorted((sig(b[0]), sig(b[-1]))))+(len(b),)
                                   for b in blocks)
                    key = tuple(types)
                    if key not in slots:
                        slots[key] = blocks
                        if not feasible(blocks, missing):
                            raise AssertionError((blocks, missing))
                count += len(slots)
        counts.append(count)
        print(n, count)
    assert counts == [233, 875]


def roots(p, prefix=()):
    if len(prefix) == len(p):
        yield prefix
        return
    for root in range(max(prefix, default=-1)+2):
        if sum(v for v, r in zip(p, prefix) if r == root)+p[len(prefix)] <= 10:
            yield from roots(p, prefix+(root,))


def blocks():
    profiles = 0
    for p in ((8, 2), (8, 1, 1), (8, 1), (8,)):
        s = 24-sum(p)
        floor = 92-sum(comb(v+1, 2) for v in p)
        threshold = max(2*s+25, 4*s-4)
        cap = max(2*s+25, 5*s-14)
        assert threshold == {14: 53, 15: 56, 16: 60}[s]
        assert 5*s-15-(threshold+1) < 6
        for r in roots(p):
            profiles += 1
            base = set(range(s))
            branches = []
            k = s
            for n in p:
                branches.append(set(range(k, k+n)))
                k += n
            labels = set(range(24))-branches[0]-{r[0]}
            assert len(labels) == 15
            sections = [base]+[b | {a} for b, a in zip(branches, r)]
            def possible(x, y):
                return any(x in g and y in g for g in sections)
            assert not any(possible(x, y) for x in branches[0] for y in labels)
            if len(p)>1:
                extra = min(branches[1])
                rest = labels-{extra}
                holes = {y for y in rest if possible(extra, y)}
                assert holes == ((branches[1]-{extra}) | ({r[1]}-{r[0]}))
                green = min(cap, threshold if s==15 else cap)-2
                green += sum(possible(x, y) for x,y in combinations(rest,2)
                             if x not in base or y not in base)
                assert comb(14, 2)-green >= 35
                print(s, floor, r, len(holes), comb(14, 2)-green)
    assert profiles == 10


if __name__ == "__main__":
    blocks()
    forest()
