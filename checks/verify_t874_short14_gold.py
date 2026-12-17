if not __debug__: raise RuntimeError('Run without optimization')

from collections import Counter
from itertools import combinations, product
from time import perf_counter

start = perf_counter()
counts = Counter()


def floor(s):
    q, b = divmod(19-s, 5)
    return 58-12*q-(b+1)**2//3


def pairs(vertices):
    return combinations(sorted(vertices), 2)


def fixed(gaps):
    # Fixed paths, including nonmaximal ones for the two-path tests.
    c = sum(gaps)
    M = {sum(gaps[:i]) for i in range(len(gaps))}
    n = c + (2 if len(M) == 3 else 1)
    I = set(range(n)) - M
    graph = [set() for _ in range(n)]

    def join(i, j):
        graph[i].add(j)
        graph[j].add(i)

    for i in range(c):
        join(i, (i+1) % c)
    for i in range(c, n):
        for j in M:
            join(i, j)
    if n == c+2:
        join(c, c+1)
    paths = [[set() for _ in graph] for _ in graph]

    def visit(i, j, mask):
        counts['path prefixes'] += 1
        paths[i][j].add(mask)
        for h in graph[j]:
            if not (mask >> h) & 1:
                visit(i, h, mask | 1 << h)

    for i in range(n):
        visit(i, i, 1 << i)
    L = [[c+1-max(mask.bit_count() for mask in ps) for ps in row]
         for row in paths]

    def compatible(first, second):
        counts['two link tests'] += 1
        a, b, r = first
        u, v, t = second
        if len({a, b, u, v}) == 2:
            return r+t <= c
        for x, y in ((u, v), (v, u)):
            # A length-zero path realizes the shared endpoint if needed.
            for A in paths[a][x]:
                for B in paths[b][y]:
                    counts['path comparisons'] += 1
                    if not A & B and A.bit_count()+B.bit_count()-2+r+t > c:
                        return False
        return True

    # Bound the size of a compatible chord family by a partition into
    # incompatible classes or direct clique recursion on candidate bits.
    edges = [e for e in pairs(I) if e[1] in graph[e[0]]]
    chords = [(i, j, 1) for i, j in pairs(I)
              if j not in graph[i] and L[i][j] >= 1]
    adj = [0]*len(chords)
    for i, j in pairs(range(len(chords))):
        if compatible(chords[i], chords[j]):
            adj[i] |= 1 << j
            adj[j] |= 1 << i

    def omega(mask):
        counts['clique steps'] += 1
        if not mask:
            return 0
        bit = mask & -mask
        rest = mask-bit
        return max(omega(rest), 1+omega(rest & adj[bit.bit_length()-1]))

    def cap(excluded, allowed):
        return (sum(excluded.isdisjoint(e) for e in edges)
                + omega(sum(1 << i for i in allowed)))

    word = ''.join(map(str, gaps))
    raw = {(i, j) for i, j in pairs(I) if L[i][j] >= 2}
    allowed_pairs = {
        '2224': {(7, 9)}, '2225': {(7, 9), (7, 10), (8, 10)},
        '2234': {(8, 10)}, '2324': {(8, 10)},
        '335': {(7, 9), (7, 10), (8, 10)}, '344': {(4, 6), (8, 10)},
        '334': {(7, 9)}
    }
    assert raw == allowed_pairs.get(word, set()), (word, raw)
    assert not any(all(L[i][j] >= 2 for i, j in pairs(T))
                   for T in combinations(I, 3))
    for i, j in raw:
        assert L[i][j] == (3 if (i,j) == (7,10) else 2)
        if L[i][j] >= 3:
            assert (i, j) == (7, 10) and word in ('2225', '335')
        ports = {u for u in M if min(L[i][u], L[j][u]) >= 2}
        common = {(7,9):{0}, (8,10):{6}} if word in ('2225','335') else {}
        assert ports == common.get((i,j), set())
        if ports:
            assert word in ('2225', '335')
            assert (i, j, sorted(ports)) in ((7, 9, [0]), (8, 10, [6]))
            assert L[9][0] == 2 if i == 7 else L[8][6] == 2
    if len(M) == 3:
        assert [set(T) for T in combinations(range(c), 3)
                if all(L[i][j] >= 3 for i, j in pairs(T))] == [M]
        for v in (c, c+1):
            assert all(L[v][w] <= 1 for w in I-{v})
            assert sum(L[v][w] >= 2 for w in M) <= 1
        limit = cap(set(), range(len(chords)))-1
        assert limit <= dict(zip(('333','334','335','344'), (3,5,8,8)))[word]
        return word, limit

    assert max(L[c][:c]) <= 2
    assert sum(L[c][i] >= 2 for i in M) <= 2
    if not raw:
        assert all(L[i][j] < 3 for i in I for j in M)
    for i in I:
        assert sum(L[i][j] >= 3 for j in M) <= 1
    long_pairs = {(i, j) for i, j in pairs(range(n)) if L[i][j] >= 4}
    assert long_pairs == {
        '2224': {(0,6)}, '2225': {(0,6),(0,7),(6,10)},
        '2234': {(0,7)}, '2324': {(0,7)}
    }.get(word, set())
    for p, q in long_pairs:
        for i in set(range(n)) - {p, q}:
            assert min(L[i][p], L[i][q]) < 4
            assert L[i][p] < 2 or L[i][q] < 4
            assert L[i][q] < 2 or L[i][p] < 4
            if min(L[i][p], L[i][q]) >= 3:
                assert word == '2234' and i == 4
    mids = {v+1 for v, gap in zip(sorted(M), gaps) if gap == 2} | {c}
    hubs = {'2224': {8}, '2225': {8,9}, '2234': {9}, '2324': {9}}.get(word, set())
    spokes = {i for i, (v, w, _) in enumerate(chords)
              if {v,w} & mids and {v,w} & hubs}
    assert bool(spokes) == bool(hubs)
    for index in spokes:
        e = chords[index]
        h, = set(e[:2]) & hubs
        other = [i for i, f in enumerate(chords)
                 if adj[index] >> i & 1 and h not in f[:2]]
        assert cap({h}, other) <= (1 if c == 10 else 2)
        for i, j in pairs(range(n)):
            for r in range(2, 5):
                if L[i][j] < r or not compatible(e, (i, j, r)):
                    continue
                assert r <= 3
                if word == '2225':
                    if i in I and j in I:
                        assert (h,i,j,r) in ((8,8,10,2), (9,7,9,2))
                    if r == 3 and {i,j} & I:
                        assert (h,i,j) in ((8,0,8), (9,6,9))
                if i in I and j in I:
                    assert h in (i,j) and r == 2
                if r == 3 and {i,j} & I:
                    assert {i,j} & I == {h}
    remainder = set(range(len(chords))) - spokes
    if word == '2225':
        assert all(set(chords[i][:2]) <= {7,8,9,10} for i in remainder)
        assert all(set(e) <= {7,8,9,10} for e in edges)
        bound = 4**2//3
    else:
        bound = cap(set(), remainder)
    assert bound <= {
        '2222':0, '2223':1, '2224':3, '2233':4, '2323':4,
        '2225':5, '2234':5, '2324':5, '2333':6
    }[word], (word, bound)
    return word, bound


def skeletons():
    data = {}
    for k, minimum in ((4,2),(3,3)):
        for gaps in product(range(minimum, 12-(k-1)*minimum), repeat=k):
            counts['gap trials'] += 1
            if sum(gaps) > 11:
                continue
            counts['admissible words'] += 1
            if min(t[i:]+t[:i] for t in (gaps,gaps[::-1])
                   for i in range(k)) != gaps:
                continue
            word, b = fixed(gaps)
            data[word] = b
    assert len(data) == 13 and counts["gap trials"] == 283 and counts["admissible words"] == 45
    return data


data = skeletons()
print(data, counts)



def blue():
    assert 8*7 + (8+7)*4 == 116
    for n in (13,14,15,16):
        assert (n-4+1)//2 >= {13:5,14:5,15:6,16:6}[n]
        assert n-8 >= (5 if n == 13 else 6)
    assert 6-2 == 4 and 6-2*2 == 2
    assert 12-5-1 == 6 and 12-5-2 == 5
    assert 12-5 >= 7 and 11-7//2-1 >= 7
    assert 11-3*3 <= 5 and 11-2*2 <= 7
    assert 11-2*3 == 5 and 11-2*2 == 7
    assert 12-(2*5-1)//2 == 8 and 3*2 > 5 and 7+4-2-1+4 >= 12
    assert 6+6-5 == 7 and 4*2 == 8 and 3*3 == 9
    for t, limit in ((2,13),(3,16)):
        assert 8+3*t > limit and 5*(t+1) > limit
        assert limit-2*t <= 10 and limit-8 < 3*t
        assert limit-2*t-8+2 < 8
    assert 6*2 <= 13 and 16-5 <= 11 and 16-6 <= 10
    assert 16-(16+6)//7 == 13
    assert 5+5-8 >= 2 and 11-2*2 <= 7
    assert 10-2-1 <= 7 and 10-5-1 <= 4
    assert 10-7+5 <= 8 and 6+5 > 10
    assert 5+5 <= 10 and 11-5 <= 6

    # Closure and the exchange after deleting t heaviest columns.
    assert 4+1 <= 5 and 4*2 <= 3*3
    for t, total in ((2,13),(3,16)):
        before = total-2*t
        assert 8 > 6 and before < 12
        assert before-8+2 < 2*4 and 4-1 == 3

    # The first deletion is global, before choosing a six-part.
    for budget in (10,11):
        assert budget-6 <= 5
        assert budget//3 <= 3
        assert budget-2*3 <= 5 and budget-2*2 <= 7
    rest = 11-5
    assert rest == 6 and rest//2 <= 3 and rest-2 <= 5
    # Changed six by seven cut. Either trim at the five-loss row,
    # or take a largest column, of loss at least two or at most one.
    assert 5-1 == 4 and rest-5 <= 1 and max(5-1,rest-5) <= 4
    assert rest-2 <= 4 and 4+1 <= 5
    # Seven by seven, with and without a degree of at least five.
    assert 10-5-1 <= 4 and 10-(9+6)//7-1 <= 7 and 8-1 <= 7

    # Restoration uses only crossings. The spare pool is outside A.
    spare = 19-8-5
    assert spare == 6 and 8-6 == 2 and 6*(8-6) <= 13
    assert 5+5 == 10 and 10-6+5 == 9 and 10-6 <= 4
    # Six by eight. A second five forces sharing. With just one five
    # shared, a maximum remaining column suffices. With none shared,
    # at most six other losses occupy three columns before the trim.
    assert 5+5-8 >= 2 and 11-2*2 <= 7 and 11-2*5 <= 1
    assert 2*5+(5-2) > 11
    remaining = 11-2
    assert remaining-(remaining+6)//7 <= 7
    other = 11-5
    assert other-(other+2)//3 <= 4 and (5-1)+1 <= 5
    assert 10-6 <= 4 and 10-2-1 <= 7 and (6-2)+1 <= 5
    # At fifteen, deleting a row removes all losses incident to it.
    # In the seven by eight cut this gives the indicated crossing cap.
    assert 16-5 <= 11 and 16-6 <= 10 and 16-(16+6)//7 <= 13

    # Labelled disjoint stars in (6,6,2). Check the failed order and
    # the actual repaired deletion and column trim on this same witness.
    A, B, C = set(range(6)), set(range(6,12)), {12,13}
    V = A | B | C
    star0 = {(0,j) for j in B-{6}}
    star6 = {(6,j) for j in (A-{0}) | {12}}
    red = star0 | star6
    assert len(V) == 14 and len(red) == 11
    assert set().union(*star0).isdisjoint(set().union(*star6))
    assert all(not {u,v} <= part for u,v in red for part in (A,B,C))

    def neighbours(v, pool):
        return {w for w in pool if (v,w) in red or (w,v) in red}

    def cross(rows, columns):
        return sum(len(neighbours(v, columns)) for v in rows)

    assert len(neighbours(0,V)) == 5
    wrong_cols = V-B-{0}
    assert len(wrong_cols) == 7 and cross(B,wrong_cols) == 6
    assert len(neighbours(6,wrong_cols)) == 6
    assert min(len(neighbours(6,wrong_cols-{j})) for j in wrong_cols) == 5
    degrees = {v:len(neighbours(v,V)) for v in V}
    drop = max(V,key=degrees.get)
    assert drop == 6 and degrees[drop] == 6
    kept = V-{drop}
    left = {(u,v) for u,v in red if {u,v} <= kept}
    assert len(kept) == 13 and len(left) == 5 and left == star0
    rows = max((part & kept for part in (A,B,C)), key=len)
    cols = kept-rows
    assert rows == A and len(cols) == 7 and cross(rows,cols) == 5
    trim = min(cols,key=lambda j:(-len(neighbours(j,rows)),j))
    assert trim == 7 and cross(rows,cols-{trim}) == 4
    print('Star regression: drop',drop,'leaves',len(left),'edges, trim',trim,
          'leaves',cross(rows,cols-{trim}),'crossings')


def nine():
    assert floor(19)-3*10-27 == 1
    assert 8+8*2 < 31 and 58-32 == 26
    assert 27+3*10 < 58
    assert 2*4+8*3-2 < 58-27
    assert 3+2*(4-1)-3*4+(10-4)//2 < 1
    assert 5+5 == 10 and 5+6 == 11
    assert 9-3 == 6 and 5+3+2+1 >= 11 and 3+5+2+1 >= 11
    assert 7-1+1 >= 7 and 5+7 >= 12
    assert 6+6 == 12 and 5+2+5 == 12
    assert 3*3*3 == 27 and 4*3+4*2+3*2 == 26
    assert max(5*4+4,4*4+8) < 26


def eight(s):
    D = 21+4*(s-8)-floor(s)
    bag = 58-floor(s)
    assert D == [0,2,4,7][s-16]
    assert s-8-D >= 4 and 12+3*(s-11) < floor(s)-21
    assert 5*2 >= 10 and 2*2 == 14-11+1 and 14-12+1 == 3
    assert (s-8-D)-2 >= 2
    assert 2*3 > 5 and 4-1 == 3
    max_edges = max(1, D//3, D//2)
    assert max_edges <= [1,1,2,3][s-16]
    assert max_edges+bag+1 <= 7 and 5+bag <= 16
    assert 4+4+3 == 11 and 4 > 8-5
    assert 3*(5-4) > 5//2
    assert min(2*(l+r-4)-l//2-r//2 for l in (3,4) for r in (3,4)) > 0
    assert max(1,D)+bag <= 7
    assert 1+3*max(2,D+1)//4+bag <= 7
    assert 2+2 > 4//2 and 4+2 >= 6
    return D


def small(s):
    d = 4*s-12-floor(s)
    assert d == [1,3,6][s-17]
    assert 7 > 3*(7-5) and 4*6-12 == 6*6//3
    assert 10+2*(s-5) < floor(s)
    assert 4*11-12+3*(s-11) < floor(s)
    assert 2*4+2*2 > 11 and 4*3 > 11 and 2*5+2 > 11
    assert (5**2)//3 == 8 and 4**2//3 == 5 and 4+4 > d
    assert 2*(3-2) <= 8-5 and 2*(5-3) <= 12-8
    assert 3+4 > d and 3*4-10 >= 0
    bag = 58-floor(s)
    for word, bound in data.items():
        c = sum(map(int, word))
        if len(word) == 3:
            for m in range(1,(s-c)//2+1):
                q = s-c-2*m
                if 4*c-12+3*(s-c)+m < floor(s):
                    continue
                assert s == 19 and m >= 13-c
                cost = 3*q
                if bound + m + cost > 19:
                    assert c == 11 and m == 2 and q == 4
                    assert 4*c-12+3*(s-c)+m == floor(s)
                    assert all((j+1)**2//3 <= 2*j for j in range(1,5))
                    assert all(j*j//3+3 < 3*j for j in range(2,5))
                    cost = 2*q
                assert bound+m+cost <= 19 and 2*17 > 16*2
            continue
        outside = s-c-1
        if word in ('2224','2225','2234','2324'):
            assert c-9+outside+bag <= 10
        if word != '2225':
            extra = d//2 if word in ('2224','2234','2324') else 0
            assert bound+outside+bag+extra <= 16
            continue
        # The bound is monotone in the aggregated bonus B.
        for B in range(d+1):
            reserve = int(B>0)
            if B+reserve > d:
                continue
            total = bound+outside+bag+B+(d-reserve-B)//2
            if total > 16:
                assert B == 5 and d == 6 and s == 19
                assert 1+(outside-B) <= 5
            if B >= 3 and B+3 <= d:
                assert bound+outside+bag+B+(d-3-B)//2 <= 16
    return d


def inherited():
    assert all(floor(s) > s*s//3 for s in range(2,12))
    assert [floor(s) for s in range(12,20)] == [43,45,46,50,53,55,57,58]
    handled = {}
    for s in range(12,20):
        for k in (0,6,7,8,9):
            counts['inherited rows'] += 1
            upper = (k*k//3+4*(s-k)) if k else 4*s-12
            if upper < floor(s):
                continue
            if k == 9:
                e = floor(s)-27-3*(s-9)
                assert e == (4,5,5,4,3,1)[s-14]
                if s < 19:
                    assert e >= 3
                    if e <= (s-9)//2:
                        assert s >= 17 and 27+e-(s-9)//2 >= 26
                    continue
                nine()
                handled[s,k] = (2, e)
            elif k == 8:
                handled[s,k] = (3, eight(s))
            else:
                assert k == 0 or k <= 7
                handled[s,k] = (4, small(s))
    assert Counter(branch for branch, _ in handled.values()) == {2:1,3:4,4:9}
    assert set(handled) == ({(19,9)} | {(s,8) for s in range(16,20)}
                            | set(product((17,18,19),(0,6,7))))
    assert counts['inherited rows'] == 40
    return handled


blue()
certificates = inherited()
print('Pairs mapped to (section, excess or deficit)', certificates)
print('Raw gap trials', counts['gap trials'], 'admissible', counts['admissible words'])
print('Canonical gap profiles', len(data), 'inherited rows replayed', counts['inherited rows'])
print('NEW_PROFILES =', len(data))
print('Internal seconds %.5f' % (perf_counter()-start))

