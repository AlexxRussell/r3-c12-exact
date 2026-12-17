"""Arithmetic and sparse marked-cycle bounds. Use python3 -B."""
from collections import Counter
from itertools import product, combinations
from math import comb

if not __debug__:
    raise RuntimeError("Assertions required")

stats=Counter()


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




def singles(m,a):
    result=[]
    for I in combinations(range(1,m),a-1):
        M=(0,)+I
        stats['mask trials']+=1
        if any(j-i+2 in range(12,m,2) or m+i-j+2 in range(12,m,2)
               or (m%2 and j-i in (1,m-1)) for i,j in combinations(M,2)):
            continue
        if any(tuple(sorted((x-y)*d%m for x in M))<M for y in M for d in (-1,1)):
            continue
        test=bound(m,1,I[0],M)
        if test is None:
            continue
        h,E,A=test
        result.append(h-a)
        if (m,a)==(13,5):
            assert M==(0,2,4,6,8)
            assert all(i<13 and j<13 for i,j in E)
            ports=set(M)
            assert all(i in ports or j in ports or (i>=9 and j>=9) for i,j in E)
            for shift in range(1,m):
                if {(x+shift)%13 for x in M}&{1,3,5,7} or {(x-shift)%13 for x in M}&{1,3,5,7}:
                    continue
                X=[j for j,(v,w) in enumerate(E)
                   if tuple(sorted(((v-shift)%13,(w-shift)%13))) in E]
                H=[sum(1<<k for k,j in enumerate(X) if A[l]>>j&1) for l in X]
                assert 13+omega(H)<31
                stats['shift intersections']+=1
    print('marked',m,a,len(result),max(result))
    return max(result)


def floor(s):
    q,b=divmod(20-s,5)
    return 66-12*q-(b+1)**2//3


def long():
    for m in range(13,21):
        h,R,J=bound(m,0,0)
        if m in (13,14,15,17):
            assert R==(6 if m==14 else 5)
            caps={a:singles(m,a) for a in range(4 if m in (13,14) else 5,R+1)}
        for s in range(m,21):
            q=s-m
            if m in (16,18,19,20):
                assert h+R*q+comb(q,2)<floor(s)
            else:
                for a in range(R+1 if q else 1):
                    stats['single sums']+=1
                    edges=caps.get(a,h)+a*q+(max(0,q-1) if m==14 else 0)
                    if edges>=floor(s):
                        assert (m,s,a)==(13,20,5) and edges==69
                        assert caps[a]+3*5+4*4<floor(s)
        if m not in (13,14,15,17):
            continue
        lo=2 if m%2 else 3
        for p in range(lo,min(20-m,4 if m%2 else 6)+1):
            for d in range(p+1 if m%2 else 1,m//2+1):
                res=bound(m,p,d)
                if not res:continue
                h,R,J=res
                for q in range(21-m-p):
                    stats['ear sums']+=1
                    add=max(0,comb(q,2)*2-max(0,2*R-J)*q) if q>=2 else 0
                    cap=h+R*q+add//2
                    assert cap<floor(m+p+q),(m,p,d,q,res,cap,floor(m+p+q))


def short():
    for s in range(2,21):
        E=floor(s)
        if s<12:
            assert E>s*s//3
            continue
        live=[]
        for a in (2,3,4):
            r=12-a
            if r*r//3+a*(s-r)>=E:
                live.append(r)
        ports=[]
        for u in product(range(6),repeat=3):
            if sum(u)!=5:continue
            stats['port sums']+=1
            v=[m-x for m,x in zip((8,7,5),u)]
            charges=sorted((max(2,5-x) for x,y in zip(u,v) for _ in range(y)),reverse=True)
            if (25-sum(x*x for x in u))//2+1+sum(charges[:s-5])>=E:
                assert s>=17 and max(v)>=7
                ports.append(u)
        print('short',s,E,live,'port survivors before blue cut',len(ports))


def arithmetic():
    for h in range(6,14):
        for u,v in product(range(2),repeat=2):
            l=13-h-u-v
            if min(h+u,h+v)<7 or l<0:continue
            D=2+2*(u+v)+u*v+comb(l,2)+(2+u+v)*l
            stats['internal sums']+=1
            if h>=8:assert D<=22
            if h==7:assert D-comb(l,2)<=23
    for h in range(8,14):
        assert 2*(h-2)>h+1


if __name__=='__main__':
    arithmetic()
    short()
    long()
    print(stats)
