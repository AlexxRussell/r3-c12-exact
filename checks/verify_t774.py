"""Fallback calculations. Uses exactly the Round 6 skeleton predicate."""
if not __debug__: raise RuntimeError('Run without optimization')

from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb
from pathlib import Path
import importlib.util

source = Path(__file__).resolve().parent / "verify_c12_dense_hosts.py"
spec = importlib.util.spec_from_file_location("dense", source)
dense = importlib.util.module_from_spec(spec)
spec.loader.exec_module(dense)
counts = Counter()


def floor(s, n=19, total=58):
    q, b = divmod(n-s, 5)
    if total == 65:
        return total - 15*q - b*(b+1)//2
    return total - 12*q - (b+1)**2//3


def masks(m, a, space):
    for S in combinations(space, a):
        counts["mask trials"] += 1
        if all(j-i not in (1, m-1) and j-i+2 not in range(12, m, 2)
               and m+i-j+2 not in range(12, m, 2) for i,j in combinations(S,2)):
            yield S


@lru_cache(None)
def marked(m, S):
    # A tuple of coordinates relative to its first point.
    result = dense.bound(m, 1, S[1], S)
    _, E, A = result
    return {e: {f for j,f in enumerate(E) if f[1]<m and A[i]>>j & 1}
            for i,e in enumerate(E) if e[1]<m}


def graph(m, S):
    b = S[0]
    B = marked(m, tuple(i-b for i in S))
    def rot(e):
        return tuple(sorted((i+b)%m for i in e))
    return {rot(e): {rot(f) for f in v} for e,v in B.items()}


def cap(m, *graphs):
    E = sorted(set.intersection(*(set(B) for B in graphs)))
    return m + dense.omega([sum(1<<j for j,f in enumerate(E)
                                 if all(f in B[e] for B in graphs)) for e in E])


def cliques(B, n, S=()):
    counts["clique nodes"] += 1
    if not n:
        yield set(S)
        return
    while len(B) >= n:
        e = min(B, key=lambda v: len(B[v]))
        T = B.pop(e)
        yield from cliques({k:v for k,v in B.items() if k in T}, n-1, S+(e,))


def odd():
    for m in (13,15,17):
        for a in (3,4,5):
            caps = []
            for S in masks(m,a,range(m)):
                if min(tuple(sorted((i-k)*d%m for i in S))
                       for k in S for d in (-1,1)) != S:
                    continue
                counts["canonical marks"] += 1
                caps.append(cap(m,graph(m,S)))
            assert max(caps) == {13:[36,34,34],15:[41,39,39],17:[48,47,46]}[m][a-3]
    masks4 = {S:graph(13,S) for S in masks(13,4,range(13))}
    assert len(masks4)==52
    for U in ((0,2,4,6),(0,2,4,8),(0,2,6,8)):
        for C in cliques(masks4[U].copy(),21):
            counts["extremal cliques"] += 1
            possible = set()
            for S,B in masks4.items():
                counts["clique mask comparisons"] += 1
                if C<=B.keys() and all(C-{e}<=B[e] for e in C):
                    possible.update(S)
            E = C | {tuple(sorted((i,(i+1)%13))) for i in range(13)}
            assert any(possible<=V and len({i for e in E if V.isdisjoint(e)
                                            for i in e})<=4
                       for V in (set(U)|{j} for j in range(13) if j not in U))
    assert counts["extremal cliques"]==6
    U=(0,2,4,6,8)
    for m in (13,15):
        M=graph(m,U)
        assert all(set(e)&set(U) or min(e)>=9 for e in M)
        for a in range(2,6):
            for S in masks(m,a,list(U)+list(range(9,m))):
                if max(S)<=8:
                    continue
                counts["second marks"]+=1
                h=cap(m,M,graph(m,S))
                if m==15:
                    assert h+15+a<58
                elif h+25+a>=58:
                    assert a<=3
                    if a==3:
                        assert h<=31


def sums():
    for m in range(13,20):
        h,R,J = dense.bound(m,0,0)
        for s in range(m,20):
            q=s-m
            if m in (16,18,19):
                assert h+R*q+comb(q,2)<floor(s)
            elif m==14:
                for a in range(7 if q else 1):
                    assert {4:27,5:25,6:23}.get(a,h)+a*q+max(0,q-1)<floor(s)
            else:
                for a in range(6 if q else 1):
                    H = ([h]*3+{13:[36,34,34],15:[41,39,39],17:[48,47,46]}[m])[a]
                    if H+a*q>=floor(s):
                        assert (m,s,a) in ((13,19,4),(13,19,5),(13,18,5),(15,19,5))
        if m in (13,14,15,17):
            for p in range(2 if m%2 else 3,min(19-m,4 if m%2 else 5)+1):
                for d in range(p+1 if m%2 else 1,m//2+1):
                    ans=dense.bound(m,p,d)
                    if ans is None:
                        continue
                    h,R,J=ans
                    for q in range(20-m-p):
                        counts["ear sums"]+=1
                        extra=max(0, q*(q-1)-q*max(0,2*R-J))//2 if q>=2 else 0
                        assert h+R*q+extra < floor(m+p+q)


def ports():
    for s in range(12,20):
        for u in product(range(6), repeat=3):
            if sum(u)!=5 or u[2]>4:
                continue
            counts["port profiles"]+=1
            v=[a-b for a,b in zip((8,7,4),u)]
            weights=sorted((max(2,5-i) for i,j in zip(u,v) for _ in range(j)), reverse=True)
            if (25-sum(i*i for i in u))//2+1+sum(weights[:s-5])>=floor(s):
                assert s>=13 and max(v)>=7


if __name__ == "__main__":
    sums()
    odd()
    ports()
    print(counts, dense.stats)
