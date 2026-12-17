"""Partial certificates for the tripartite host. See the printed open cases."""
if not __debug__: raise RuntimeError('Run without optimization')

from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb
from time import perf_counter

counts = Counter()
stats = Counter()


def floor(s):
    q, b = divmod(19-s, 5)
    return 58-12*q-(b+1)**2//3


def floors():
    assert 8*7+8*4+7*4 == 116
    assert all(floor(s) > s*s//3 for s in range(2,12))
    assert [floor(s) for s in range(12,20)] == [43,45,46,50,53,55,57,58]


def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b


def omega(adj):
    stats['omega']+=1
    best=0
    def visit(available,depth):
        nonlocal best
        stats['branches']+=1
        best=max(best,depth)
        if depth+available.bit_count()<=best:
            return
        rest=available
        order=[]
        c=0
        while rest:
            c+=1
            free=rest
            while free:
                v=free&-free
                i=v.bit_length()-1
                rest-=v
                free=(free-v)&~adj[i]
                order.append((i,c))
        for i,c in reversed(order):
            if c+depth<=best:
                break
            visit(available&adj[i],depth+1)
            available^=1<<i
    visit((1<<len(adj))-1,0)
    return best


def bound(m,p,d,marked=None):
    stats['skeletons']+=1
    n=m+p
    F=[0]*n
    for path in [list(range(m))+[0],([0]+list(range(m,n))+[d]) if p else []]:
        for i,j in zip(path,path[1:]):
            F[i]|=1<<j
            F[j]|=1<<i
    if marked:
        for i in marked:
            F[m]|=1<<i
            F[i]|=1<<m
    lengths=list(range(12,m,2))+(list(range(m+1,n+3)) if m%2 else [])
    top=max(lengths)
    paths=[[[] for _ in range(top)] for _ in F]
    ends=[[0]*n for _ in range(top)]
    for i in range(n):
        paths[i][0].append((i,1<<i))
        for t in range(1,top):
            for j,mask in paths[i][t-1]:
                for k in bits(F[j]&~mask):
                    paths[i][t].append((k,mask|(1<<k)))
                    ends[t][i]|=1<<k
            stats['path steps']+=len(paths[i][t])
    E=[]
    loc=[[-1]*n for _ in F]
    for i,j in combinations(range(n),2):
        forbidden=any(ends[t-1][i]>>j&1 for t in lengths)
        if F[i]>>j&1:
            if forbidden:
                return None
        elif not forbidden:
            loc[i][j]=loc[j][i]=len(E)
            E.append((i,j))
    A=[(1<<len(E))-1-(1<<i) for i in range(len(E))]
    pairs=0
    for z,(i,j) in enumerate(E):
        disallowed=0
        for t in lengths:
            for a in range(t-1):
                left=paths[i][a]
                right=paths[j][t-2-a]
                pairs+=len(left)*len(right)
                for u,X in left:
                    for v,Y in right:
                        if not X&Y and loc[u][v]>=0:
                            disallowed|=1<<loc[u][v]
        A[z]&=~disallowed
    stats['path pairs']+=pairs
    h=sum(x.bit_count() for x in F)//2+omega(A)
    if marked: return h,E,A
    links=[0]*n
    joint=[0]*n
    for r,M in [(1,links),(2,joint)]:
        for i in range(n):
            for j in range(i,n):
                if i==j and r==1:
                    continue
                if any(ends[t-r-1][i]>>j&1 for t in lengths):
                    continue
                if m%2 and i!=j and i<m and j<m and min(j-i,m+i-j)<r+1:
                    continue
                if p and ((i<m<=j and ((j-m<r and i!=d) or (n-1-j<r and i!=0)))
                          or (m<=i<j and j-i<=r)):
                    continue
                M[i]|=1<<j
                M[j]|=1<<i
    R=omega(links)
    J=omega([x|(y<<n) for x,y in zip(links,joint)]+
            [(x<<n)|y for x,y in zip(links,joint)])
    return h,R,J


def masks(m, a, space):
    for S in combinations(space, a):
        counts["mask trials"] += 1
        if all((m%2==0 or j-i not in (1, m-1)) and j-i+2 not in range(12, m, 2)
               and m+i-j+2 not in range(12, m, 2) for i,j in combinations(S,2)):
            yield S


@lru_cache(None)
def marked(m, S):
    # A tuple of coordinates relative to its first point.
    result = bound(m, 1, S[1], S)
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
    return m + omega([sum(1<<j for j,f in enumerate(E)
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


def markings():
    for m in (13,14,15,17):
        for a in ((4,5,6) if m == 14 else (3,4,5)):
            caps = []
            representatives = []
            for S in masks(m,a,range(m)):
                if min(tuple(sorted((i-k)*d%m for i in S))
                       for k in S for d in (-1,1)) != S:
                    continue
                counts["canonical marks"] += 1
                representatives.append(S)
                caps.append(bound(m,1,S[1],S)[0]-a if m==14 else cap(m,graph(m,S)))
            if (m,a)==(13,4):
                assert representatives == [(0,2,4,6),(0,2,4,8),(0,2,6,8)]
            if a==5 and m in (13,15):
                assert representatives == [(0,2,4,6,8)]
            if m==14:
                assert len(caps)==[16,8,4][a-4]
                assert max(caps)==[27,25,23][a-4]
                continue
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
                else:
                    assert h+20+a<57
                if m==13 and h+25+a>=58:
                    assert a<=3
                    if a==3:
                        assert h<=31


def sums():
    residual = set()
    for m in range(13,20):
        h,R,J = bound(m,0,0)
        print("cycle", m, h, R, J)
        if m in (13,14,15,17):
            assert R == (6 if m == 14 else 5)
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
                        residual.add((m,s,a))
        if m in (13,14,15,17):
            for p in range(2 if m%2 else 3,min(19-m,4 if m%2 else 5)+1):
                for d in range(p+1 if m%2 else 1,m//2+1):
                    ans=bound(m,p,d)
                    if ans is None:
                        continue
                    h,R,J=ans
                    for q in range(20-m-p):
                        counts["ear sums"]+=1
                        extra=max(0, q*(q-1)-q*max(0,2*R-J))//2 if q>=2 else 0
                        assert h+R*q+extra < floor(m+p+q)


    assert residual == {(13,19,4),(13,19,5),(13,18,5),(15,19,5)}
    assert 34+6*4==58 and 34+6*5-3*3<58 and 31+6*5-2*2<58
    assert all(14-x>=6 for x in (6,7,8))
    assert 7+5>=12 and 7+2+4>=12
    markings()


def ports():
    expected = {
        '014':[0,3,3,4,6,8,11], '023':[2,4,3,3,4,5,6], '032':[2,4,3,2,2,2,3],
        '041':[0,3,3,4,4,4,5], '050':[-1,0,1,3,6,6,7], '104':[-1,2,2,3,5,7,10],
        '113':[-1,-1,-1,-1,1,3,4], '122':[-1,-1,-1,-1,-1,-1,0],
        '140':[-1,-1,-1,0,0,0,1], '203':[0,2,1,1,2,3,4],
        '302':[0,2,0,-1,-1,-1,0], '401':[-1,2,2,1,1,1,2],
        '500':[-1,0,1,3,3,3,4]
    }
    found = {}
    for s in range(12,20):
        for u in product(range(6), repeat=3):
            counts["port trials"] += 1
            if sum(u)!=5 or u[2]>4:
                continue
            counts["port profiles"] += 1
            v=[a-b for a,b in zip((8,7,4),u)]
            weights=sorted((max(2,5-i) for i,j in zip(u,v) for _ in range(j)), reverse=True)
            slack = (25-sum(i*i for i in u))//2+1+sum(weights[:s-5])-floor(s)
            if slack < 0:
                continue
            assert s >= 13 and max(v) in (7,8) and sum(v)==14
            key=''.join(map(str,u))
            found.setdefault(key,[-1]*7)[s-13]=slack
            bags=19-s
            assert bags<=6 and bags<2*5
            # Two or more stars. At 15 only one component could reach six.
            budget=5*s-15-floor(s)
            if budget>=10:
                size=max(2,(budget-5)//3)
                assert size+bags<=5 or (s==15 and size==2 and bags==4)
            # One star. One free deletion suffices unless centred on a tight side.
            if max(v)==8:
                assert u[0]==0
                leaves=(slack-1)//3
                assert leaves<=1 or leaves+1+bags<=5
            counts["port eliminations"] += 1
    assert found==expected and counts["port eliminations"]==71


def path_lists():
    for h in (7,8):
        lists=[a for r in range(h-4,5) for a in combinations(range(1,h+1),r)
               if all(j-i>=2 for i,j in combinations(a,2))]
        answers=[]
        # The map (a,b) -> (a,b-1) includes equal lists.
        for a,b in combinations(range(len(lists)+1),2):
            x,y=lists[a],lists[b-1]
            counts["path list comparisons"]+=1
            if all(i==j or abs(i-j)>=3 for i in x for j in y):
                answers.append((x,y))
        assert answers==([((1,4,7),(1,4,7))] if h==7 else [])


def ten_core():
    survivors=[]
    def between(v):
        return sum(a*b for a,b in combinations(v,2))
    totals_list=[(x,y,10-x-y) for x in range(11) for y in range(x+1)
                 if 0<=10-x-y<=y and between((x,y,10-x-y))>=30]
    assert totals_list==[(4,3,3),(4,4,2),(5,3,2)]
    for totals in totals_list:
        for u in product(*(range(i+1) for i in totals)):
            counts["ten trials"]+=1
            v=tuple(a-b for a,b in zip(totals,u))
            z=sum(v)
            if not 5<=z<=9:
                continue
            counts["ten profiles"]+=1
            h=min((z*(z-4)-3)//2,between(v),(z-max(v))*(z-4))
            h+=between(u)+sum(x*(z-y) for x,y in zip(u,v))
            if h>=30:
                survivors.append((z,''.join(map(str,u)),''.join(map(str,v)),h))
    assert sorted(survivors)==[(5,'023','410',30),(5,'032','401',30),
                               (5,'032','500',31),(7,'003','430',30),
                               (7,'030','403',30),(8,'002','440',30)]
    for s in range(12,20):
        assert floor(s)-5*(s-11)//2>=38
        assert floor(s)-4*(s-10)>=22
        assert floor(s)-3*(s-10)-1>= (32 if s<19 else 30)
        assert 33+2*(s-10)+2<floor(s)
        if s<19:
            assert floor(s)-4*(s-10)>24
        if s<16:
            assert floor(s)-4*(s-10)>29
        for r in (8,9,10):
            if r*r//3+(12-r)*(s-r)>=floor(s):
                assert r==8 and s>=16 and floor(s)-21-3*(s-8)>=4


def remaining_short():
    open_cases=[]
    for s in range(12,20):
        for k in (0,6,7,8,9):
            counts["short rows"]+=1
            limit = 4*s-12 if not k else k*k//3+4*(s-k)
            if limit<floor(s):
                continue
            if k==9:
                excess=floor(s)-27-3*(s-9)
                assert excess==(4,5,5,4,3,1)[s-14]
                if s<19:
                    assert excess>=3
                    if excess <= (s-9)//2:
                        assert s>=17 and 27+excess-(s-9)//2>=26
                    continue
            open_cases.append((s,k))
    assert open_cases == ([(16,8)]+[(s,k) for s in (17,18,19)
                                   for k in (0,6,7,8)]+[(19,9)])
    print("PARTIAL. Open (block order, core order) pairs, zero denotes empty:",open_cases)
    print("These are unresolved necessary cases. No tripartite arrow certified.")


if __name__=="__main__":
    start=perf_counter()
    floors()
    ports()
    path_lists()
    ten_core()
    sums()
    remaining_short()
    print(dict(counts),dict(stats))
    print(f"Elapsed {perf_counter()-start:.4f} s")
