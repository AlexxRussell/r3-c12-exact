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


def extend(families):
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


if __name__ == '__main__':
    fam=[()]
    for i in range(6):
        fam=extend(fam)

    actual = Counter(target(r) for r in fam)
    assert actual == {(6,4):81, (6,2):52, (5,3):33, (6,3):27,
                      (4,0):21, (4,1):13, (6,1):6, (6,0):3}
    old = 0
    failures = []
    for r in fam:
        cost = sum(max(0,(a & b).bit_count()-2) for a,b in combinations(r,2))
        old += cost <= 2
        if not alt(r) and not alt(tuple(x^255 for x in r)):
            failures.append(r)
    print('Completed', len(fam), 'overlap', old, 'new', len(fam)-old)
    print('Residual profiles', failures)
    assert (len(fam),old)==(236,61)
    assert not failures
