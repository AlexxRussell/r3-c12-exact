"""Regression checks for the skewed hosts. No search over colourings."""
from itertools import combinations, permutations, product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def gap_checks():
    # Label sets on a path of five rows with at most three defects.
    # A spare label can render one gap unused, but all four gaps must match.
    gaps = ((0, 1), (1, 2), (2, 3), (3, 4))
    red = 0
    for defects in combinations(range(25), 3):
        missing = {divmod(i, 5) for i in defects}
        columns = tuple(tuple(r for r in range(5) if (r, j) in missing)
                        for j in range(5))
        if columns != tuple(sorted(columns)):
            continue
        choices = [{j for j in range(5) if (a, j) not in missing
                    and (b, j) not in missing} for a, b in gaps]
        for size in (1, 2, 3, 4):
            for sub in combinations(choices, size):
                assert len(set.union(*sub)) >= size
        red += 1
    # At most two excluded U labels, so use any remaining four.
    blue = 0
    for omissions in product(range(4), repeat=4):
        if any(v > max(omissions[:i], default=-1)+1
               for i, v in enumerate(omissions)):
            continue

        def fits(order):
            choices = [set(range(4)) - {omissions[a], omissions[b]}
                       for a, b in zip(order, order[1:])]
            return any(all(x in y for x, y in zip(reps, choices))
                       for reps in permutations(range(4), 3))
        assert fits((0, 1, 2, 3)) or fits((0, 2, 1, 3))
        blue += 1

    assert (red, blue) == (95, 15)
    return red, blue


def junctions():
    # Four rows per wing. The junction only needs one neighbour per wing.
    # 0..9 are the two label classes. The last label is e = 10.
    e = 10
    profiles = trials = 0
    for h in range(5, 8):
        sides = (set(range(h)), set(range(h, 10)))
        wings = (set(range(11, 15)), set(range(15, 19)))
        for i, j in product(range(2), repeat=2):
            a = min(sides[i])
            b = min(sides[j] - {a})
            small = {a, b, e}
            large = set(range(11)) - small
            profiles += 1
            graphs = [set(), set()]

            def add(colour, u, v):
                assert u != v
                assert (u in small and v in large or v in small and u in large
                        or (u >= 11) != (v >= 11))
                graphs[colour].update(((u, v), (v, u)))

            def check(colour, seq):
                nonlocal trials
                assert len(seq) == len(set(seq)) == 12
                assert all(edge in graphs[colour]
                           for edge in zip(seq, seq[1:] + seq[:1]))
                trials += 1

            def go(colour, side, start, end, count, avoid=()):
                rows = sorted(wings[side ^ colour])[:count]
                internal = sorted(sides[side] - {start, end} - set(avoid))
                return [start] + [x for pair in zip(rows, internal[:count-1]+[end])
                                  for x in pair]

            for side in range(2):
                add(0, e, min(wings[side]))
                for v in sides[side]:
                    for colour in range(2):
                        for row in wings[side ^ colour]:
                            add(colour, row, v)
            for centre, side, colour in ((b, j, 0), (a, i, 1)):
                for v in sides[1-side] & large:
                    add(colour, centre, v)
            for side in range(2):
                for t in sides[side] & large:
                    add(0, e, t)
                    v = min((sides[1-j] & large) - {t})
                    u, w = (b, v) if side == j else (v, b)
                    check(0, go(0, side, t, u, 3-side)
                          + go(0, 1-side, e, w, 2+side)[::-1])
                    graphs[0].difference_update(((e, t), (t, e)))
                    add(1, e, t)
            if len(sides[1] & large) == 1:
                p, q, r, s, t, u = sorted(sides[0])[:6]
                x, y, z, w = sorted(wings[1])
                check(1, [a, p, x, q, y, r, e, s, z, t, w, u])
                continue
            for t in sides[i] & large:
                add(1, a, t)
                v = min(sides[1-i] & large)
                u, w = (t, v) if i == 0 else (v, t)
                f = min(sides[0] & large - {u})
                g = min(sides[1] & large - {w})
                check(1, [a] + go(1, 0, u, f, 3, {a}) + [e]
                      + go(1, 1, g, w, 1, {a}))
                graphs[1].difference_update(((a, t), (t, a)))
                add(0, a, t)
                if i != j:
                    seq = go(0, i, e, a, 3-i, {t}) + [t]
                    seq += go(0, j, e, b, 3-j)[:0:-1]
                else:
                    v = min(sides[1-i] & large)
                    rows = sorted(wings[i])
                    seq = [e, rows[0], a, t, rows[1]]
                    if i == 0:
                        seq += [min(sides[i] - {a, b, t}), rows[2]]
                    seq += [b] + go(0, 1-i, e, v, 2+i)[:0:-1]
                check(0, seq)
    assert (profiles, trials) == (12, 179)
    return profiles, trials


if __name__ == "__main__":
    print("Junction placements and explicit cycles:", junctions())
    print("Red and blue gap tests:", gap_checks())
