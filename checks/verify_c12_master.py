"""Finite incidence witnesses for the order 24 reduction. Run with python3 -B."""
from collections import Counter
from itertools import combinations, product
from math import comb
import sys

if not __debug__:
    raise RuntimeError("Assertions required")

V = set(range(24))
LONG = dict(enumerate((39,44,49,54,63,70,76,81,85,88,90,91),13))
stats = Counter()
detail = 'detail' in sys.argv


def parts(n, top=10):
    if not n:
        yield ()
    for i in range(min(top,n),0,-1):
        for q in parts(n-i,i):
            yield (i,)+q


def roots(p, r=()):
    if len(r)==len(p):
        yield r
        return
    for a in range(max(r,default=-1)+2):
        if p[len(r)]+sum(t for t,z in zip(p,r) if z==a)<=10:
            yield from roots(p,r+(a,))


def tri(t):
    return t*(t+1)//2


def floor(p):
    return 92-sum(map(tri,p))


def build(s,p,r,inside=None):
    assert len(p)==len(r) and set(r)<=set(range(s))
    assert all(sum(m for m,b in zip(p,r) if a==b)<=10 for a in set(r))
    bags=[]
    n=s
    for m in p:
        bags.append(set(range(n,n+m)))
        n+=m
    assert n==24
    G=[set() for _ in range(n)]
    if inside is None:
        inside=combinations(range(s),2)
    for i,j in inside:
        assert 0<=i<s and 0<=j<s and i!=j
        G[i].add(j)
        G[j].add(i)
    for X,z in zip(bags,r):
        for i in X|{z}:
            G[i].update((X|{z})-{i})
    return bags,G


def check(G,groups,sizes,maxholes=0,split=False):
    assert tuple(map(len,groups))==sizes
    used=set().union(*groups)
    assert used<=V and len(used)==sum(sizes)
    faults=[(i,j) for a,b in combinations(groups,2) for i in a for j in b if j in G[i]]
    if sizes==(11,12):
        assert len(faults)<=2 or (len(faults)==3 and len({j for _,j in faults})==1)
    else:
        assert not faults
    if split:
        faults=[(i,j) for i,j in combinations(sorted(groups[0]),2) if j in G[i]]
        assert len(faults)<=maxholes
    stats['validated']+=1
    if detail:
        print(sizes,list(map(sorted,groups)),sorted(faults))
    return faults


def rectangle(s,p,r,bags,G):
    # Omit one vertex, then prescribe which of the remaining centre vertices are points.
    # Nonroots and bag vertices within a bag are twins for this calculation.
    Z=set(r)
    C=set(range(s))
    for o in sorted(Z)+sorted(C-Z)[:1]+[max(x) for x in bags]:
        F=sorted(C-Z-{o})
        R=sorted(Z-{o})
        for k in range(len(F)+1):
            for w in product((0,1),repeat=len(R)):
                stats['core trials']+=1
                z=k+sum(w)
                lost=z*(s-(o<s)-z)
                if lost>3 or z>11 or s-(o<s)-z>12:
                    continue
                left=set(F[:k])|{a for a,t in zip(R,w) if t}
                def search(i,A,h):
                    if i==len(p):
                        stats['allocation leaves']+=1
                        if len(A)==11:
                            B=V-A-{o}
                            if h<3 or any(len(G[b]&A)==3 for b in B):
                                return A,B
                        return
                    X=sorted(bags[i]-{o})
                    a=r[i]
                    for t in range(max(0,11-len(A)-sum(p[i+1:])),min(11-len(A),len(X))+1):
                        stats['bag trials']+=1
                        f=h+(t+(a in A))*(len(X)-t+(a!=o and a not in A))
                        if f<=3:
                            ans=search(i+1,A|set(X[:t]),f)
                            if ans:
                                return ans
                hit=search(0,left,lost)
                if hit:
                    faults=check(G,hit,(11,12))
                    stats['A3',len(faults),len({i for i,j in faults}),len({j for i,j in faults})]+=1
                    return True
    return False


targets=((10,8,3),(10,7,4),(9,8,3),(9,7,4),(8,7,5),(10,6,6),(9,6,6),(8,7,4),(7,7,4))


def triples(r,bags,G):
    witnesses={}
    for word in product(range(3),repeat=len(r)):
        stats['bag words']+=1
        A,B=[set().union(*(X for X,t in zip(bags,word) if t==j)) for j in (1,2)]
        C=V-A-B-{i for i,t in zip(r,word) if t}
        groups=sorted((A,B,C),key=len,reverse=True)
        for target in targets:
            if target not in witnesses and all(len(x)>=m for x,m in zip(groups,target)):
                witnesses[target]=[set(sorted(x)[:m]) for x,m in zip(groups,target)]
    assert witnesses
    first=next(t for t in targets if t in witnesses)
    check(G,witnesses[first],first)
    return first,witnesses


def vertex():
    triples23=tuple(p for p in parts(23) if len(p)==3)
    assert triples23==((10,10,3),(10,9,4),(10,8,5),(10,7,6),
                       (9,9,5),(9,8,6),(9,7,7),(8,8,7))
    charges=Counter()
    for t in triples23:
        bags,G=build_vertex(t)
        target=next(u for u in [(10,10,3),(9,7,4),(8,7,5)] if all(a>=b for a,b in zip(t,u)))
        check(G,[set(sorted(x)[:m]) for x,m in zip(bags,target)],target)
        charges[target]+=1
        print('vertex',t,'uses',target)
    assert charges=={(10,10,3):1,(9,7,4):6,(8,7,5):1}


def build_vertex(p):
    # The omitted centre is 23, with no bound needed on its incidences.
    n=0
    X=[]
    G=[{23} for _ in range(23)]+[set(range(23))]
    for m in p:
        bag=set(range(n,n+m))
        X.append(bag)
        for i in bag:
            G[i].update(bag-{i})
        n+=m
    assert n==23
    return X,G


def linear_patterns():
    for s in range(3,25):
        caps=([('small',comb(s,2))] if s<12 else
              [('short',max(2*s+25,5*s-14)),('long',LONG.get(s,0))])
        for p in parts(24-s):
            stats['partitions generated']+=1
            if len(p)>s:
                continue
            for mode,cap in caps:
                if floor(p)>cap:
                    continue
                stats['mass',mode]+=1
                assignments=([tuple(range(len(p)))] if s<12 else list(roots(p)))
                assert assignments
                for r in assignments:
                    stats['rooted',mode]+=1
                    yield mode,cap,s,p,r


def row_bound(s,p,r,bags,G,cap):
    X=bags[0]
    L=V-X-{r[0]}
    n=p[0]
    check(G,[X,L],(n,23-n))
    charge=sum(len(G[i]&L) for i in L)//2
    exterior=charge-comb(s-1,2)
    green=min(charge,cap-2+exterior)
    if s==15 and cap==61:
        # Either e<=56 or strict stability with 9 nonports after deleting a root.
        assert p==(9,) and exterior==0 and max(2*s+25,4*s-4)==56
        assert 5*s-15-57<min(6,10)
        green=max(56-2,comb(14,2)-(comb(9,2)-1))
    if (s,p)==(12,(9,3)):
        assert green==53 and exterior==6
    need={9:35,10:24}[n]
    f=comb(len(L),2)-green
    assert f>=need
    stats['row',s,n,f]+=1
    return 'R'+str(n)


def early(mode,cap,s,p,r,first):
    bags,G=build(s,p,r)
    if rectangle(s,p,r,bags,G):
        first['A3']+=1
        return 'A3'
    t,w=triples(r,bags,G)
    first[t]+=1
    if p[0]>=9:
        return row_bound(s,p,r,bags,G,cap)
    for a in [(9,7,4),(9,6,6),(8,7,5),(9,8,3)]:
        if a in w:
            check(G,w[a],a)
            if a==(9,8,3):
                stats['also 1083',s,p]=(10,8,3) in w
            return a
    raise AssertionError((s,p,r))


def defects(D):
    if D>=0:
        yield ()
    if D>=-1:
        yield (2,)
    for q in range(3,2+D//3):
        yield (q,)
    if D>=10:
        assert D<14
        yield (2,2)


def positions(r,classes):
    # Distinct root names in first-appearance order. Within a class use initial slots.
    names=len(set(r))
    for word in product(range(len(classes)),repeat=names):
        stats['position trials']+=1
        used=Counter(word)
        if any(used[t]>len(classes[t]) for t in used):
            continue
        a=[classes[t][word[:j].count(t)] for j,t in enumerate(word)]
        yield tuple(a[x] for x in r)


def groups(G,pool):
    blocks=[]
    rest=pool.copy()
    while rest:
        start=min(rest)
        stack=[start]
        block={start}
        rest.remove(start)
        while stack:
            x=stack.pop()
            new=G[x]&rest
            stack.extend(sorted(new))
            block.update(new)
            rest-=new
        blocks.append(block)
    return sorted(blocks,key=lambda a:-len(a))


def pack(G,pool,target):
    B=groups(G,pool)
    def place(i,capacities):
        stats['packing calls']+=1
        if i==len(B):
            return [] if not any(capacities) else None
        for j,c in enumerate(capacities):
            if c>=len(B[i]) and c not in capacities[:j]:
                z=list(capacities)
                z[j]-=len(B[i])
                ans=place(i+1,z)
                if ans is not None:
                    return [j]+ans
    word=place(0,target)
    if word is not None:
        A=[set().union(*(b for b,k in zip(B,word) if k==j)) for j in range(3)]
        check(G,A,target)
        return True
    return False


def large(s,p,r):
    E=floor(p)
    D=5*s-15-E
    H=max(2*s+25,4*s-4)
    assert E>H or (E==H and s in (17,24) and len(p)<=1)
    shapes=list(defects(D))
    if E==H:
        shapes+=['K8']
    for shape in shapes:
        if shape=='K8':
            U=list(range(4))
            classes=[U,list(range(4,8)),list(range(8,s))]
            extras=list(combinations(range(4,8),2))
            cut=set(range(5,8))
        else:
            U=list(range(5))
            classes=[U]
            extras=[]
            cut=set()
            i=5
            for q in shape:
                if q==2:
                    classes.append([i,i+1])
                else:
                    classes.extend([[i],list(range(i+1,i+q))])
                extras.extend((i,j) for j in range(i+1,i+q))
                cut.add(i)
                i+=q
            classes.append(list(range(i,s)))
        # A conservative supergraph. Restore all port pairs even for restricted stars.
        inside=[(i,j) for i,j in combinations(range(s),2) if i in U]+extras
        for a in positions(r,classes):
            if detail:
                print('large',s,p,shape,a)
            stats['type',s,str(shape)]+=1
            bags,G=build(s,p,a,inside)
            N=set(range(s))-set(U)
            pool=V-set(U)
            if s>=23:
                assert len(N-cut)>=17
                check(G,[set(sorted(N-cut)[:17])],(17,),split=True)
                yield 'H0'
                continue
            assert len(pool)==(20 if shape=='K8' else 19)
            if len(pool)==20:
                # The four clique vertices stay together, and so do the nine twins.
                keep=pool-{a[0]} if a[0] in N else pool-{4}
                assert pack(G,keep,(8,7,4))
                yield 'T874'
                continue
            if pack(G,pool,(8,7,4)):
                yield 'T874'
            else:
                assert a[0] in N
                assert pack(G,pool-{a[0]},(7,7,4))
                # A stronger split alternative in precisely these cases.
                rows=set().union(*bags) if len(bags[0])==6 else set(bags[0])
                L=pool-{a[0]}-rows
                if any(G[x]&L for x in rows):
                    assert p==(6,1) and a==(5,6)
                    rows=bags[0]|{a[0]}
                    L=pool-{a[1]}-rows
                holes=check(G,[L,rows],(11,7),3,True)
                if len(holes)==3:
                    assert len(set().union(*(set(pair) for pair in holes)))==3
                if len(holes)==2:
                    assert s==15 and a[0]==a[1]
                stats['split',s,len(holes)]+=1
                yield 'T774'

def main():
    vertex()
    small=Counter()
    old=Counter()
    mid=Counter()
    later=Counter()
    base=Counter()
    rows=Counter()
    for mode,cap,s,p,r in linear_patterns():
        if detail:
            print(mode,s,p,r)
        if s<12:
            t=early(mode,cap,s,p,r,old)
            small[t]+=1
            rows[s,t]+=1
        elif s<14:
            t=early(mode,cap,s,p,r,Counter())
            mid[mode,s,p,t]+=1
        elif p and p[0]>=9:
            bags,G=build(s,p,r)
            t=row_bound(s,p,r,bags,G,cap)
            mid[mode,s,p,t]+=1
        elif p and p[0]==8:
            bags,G=build(s,p,r)
            check(G,[bags[0],V-bags[0]-{r[0]}],(8,15))
            base[s,p]+=1
        else:
            assert mode=='short'
            for t in large(s,p,r):
                later[s,p,t]+=1
    print('provisional',old)
    print('small',small,rows)
    print('middle',mid)
    print('base',base)
    print('late',later,sum(later.values()))
    assert old==dict(zip(('A3',)+targets[:6],(57,21,8,10,7,8,1)))
    assert small=={'A3':57,'R9':16,'R10':10,(9,7,4):18,(9,6,6):2,(8,7,5):7,(9,8,3):2}
    assert sum(v for (m,s,p,t),v in mid.items() if s==12)==23
    assert sum(v for (m,s,p,t),v in mid.items() if s==12 and t=='A3')==20
    assert sum(v for (m,s,p,t),v in mid.items() if s==13 and t=='A3')==8
    assert sum(mid.values())==37 and sum(base.values())==10
    assert [stats['rooted',k] for k in ('small','short','long')]==[112,75,3]
    counts=Counter()
    for (s,p,t),v in later.items():
        counts[t]+=v
    assert counts=={'H0':20,'T874':241,'T774':16}
    print('large total',counts)
    print('accounting',stats)


if __name__=='__main__':
    main()
