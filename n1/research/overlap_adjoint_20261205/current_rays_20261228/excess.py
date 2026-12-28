"""Direct integral lifting columns on an axis with a varying even series."""
from collections import Counter
from functools import lru_cache
from itertools import chain, product
assert __debug__
Z=(0,0)


def add(tab, key, n):
    if n:
        tab[key] += n
        if not tab[key]:
            del tab[key]


def mon(A):
    return product(range(A[0]+1),range(A[1]+1))


def minus(A,U):
    return A[0]-U[0],A[1]-U[1]


def letters(d):
    return [(a,i-a) for i in range(1,d+1) for a in range(i+1)]


def wt(I):
    return sum(map(sum,I))


def insert(t,U):
    return tuple(sorted(t+(U,)))


def contract(P,U,graded=True):
    ans=Counter()
    for (I,t),v in P.items():
        for k,A in enumerate(I):
            D=minus(A,U)
            if min(D)>=0:
                add(ans,(I[:k]+I[k+1:],insert(t,D)),(-1 if graded and k%2 else 1)*v)
    return ans


def append_current(P,A):
    ans=Counter()
    direction=int(not A[0])
    for D in mon(A):
        U=minus(A,D)
        if U[direction]==0:
            continue
        for (I,t),v in P.items():
            if U not in I:
                sign=(-1)**sum(E>U for E in I)
                add(ans,(insert(I,U),insert(t,D)),v*U[direction]*sign)
    return ans


def append_norm(P,A):
    ans=Counter()
    for D in mon(A):
        U=minus(A,D)
        for (I,t),v in P.items():
            add(ans,(I,insert(insert(t,D),U)),v)
    return ans


def column(W,U,h,graded=True):
    r=len(W)
    # Least-cost set breaking ties in favor of entries of W.
    M=tuple(sorted(sorted(letters(6),key=lambda a:(sum(a),a not in W,a))[:r]))
    missing=sorted(set(M)-set(W))
    extra=sorted(set(W)-set(M))
    P={(M,(Z,)*(r%2)):1}
    lead=1
    for i in missing:
        P=contract(P,i,graded)
        lead*=(-1)**M.index(i)
        M=tuple(a for a in M if a!=i)
    for i in extra:
        P=append_current(P,i)
        lead*=(-1)**sum(E>i for E in M)*(i[0] or i[1])
        M=insert(M,i)
    for i in U:
        P=append_norm(P,i)
        lead*=2
    power=h-r%2-2*len(missing)-2*len(U)
    assert power>=0 and power%2==0 and M==W
    return {(I,(Z,)*power+t):v for (I,t),v in P.items()},lead


@lru_cache(None)
def words(r,degree,start):
    if not r:
        return ((),) if degree==0 else ()
    if degree<0 or start+r>len(L) or wt(L[start:start+r])>degree:
        return ()
    return (tuple((L[start],)+tail for tail in words(r-1,degree-sum(L[start]),start+1))
            +words(r,degree,start+1))


def even(degree,start=0):
    if degree==0:
        yield ()
    for i in range(start,len(L)):
        a=L[i]
        if sum(a)>degree:
            break
        for t in even(degree-sum(a),i):
            yield (a,)+t


def key(I,T):
    return wt(I),-(len(T)-T.count(Z))


def bidegree(I,T):
    return tuple(sum(z[i] for z in I+T) for i in (0,1))


def test(r,e):
    h=2*e+r%2
    low=wt(L[:r])
    count=off=sign=0
    for a in range(e+1):
        for I,U in product(words(r,low+a,0),even(e-a)):
            W=tuple(sorted(I))
            T=(Z,)*(h-len(U))+tuple(sorted(U))
            P,lead=column(W,U,h)
            assert P.pop((W,T))==lead!=0
            count+=1
            off+=len(P)
            for X,Y in P:
                assert len(X)==r and len(Y)==h and bidegree(X,Y)==bidegree(W,T)
                assert key(X,Y)<key(W,T)
            if a>0 and e==2:
                bad,_=column(W,U,h,False)
                sign+=bad[(W,T)]!=lead
    # Independent dimension by even/odd coefficient recurrence.
    dp={(0,0,0):1}
    for parity,jets in ((1,L),(0,[Z]+L)):
        for jet in jets:
            d=sum(jet)
            old=list(dp.items())
            for (s,k,w),v in old:
                for m in range(1,1+(1 if parity else h-k)):
                    i,l,t=s+parity*m,k+(1-parity)*m,w+d*m
                    if i>r or t>low+e or t+wt(L[i:r])>low+e:
                        break
                    dp[(i,l,t)]=dp.get((i,l,t),0)+v
    assert count==dp.get((r,h,low+e),0)
    return count,off,sign


if __name__=="__main__":
    # For r<=14 and e<=3 no odd jet can exceed order 4+3.
    L=letters(7)
    sums=[0,0,0]
    for r in range(15):
        data=[test(r,e) for e in range(4)]
        vals=list(map(sum,zip(*data)))
        sums=[a+b for a,b in zip(sums,vals)]
        print(r,*[v[0] for v in data],"lower",vals[1],"sign",vals[2])
    assert sums[1]>0 and sums[2]>0
    print("pivots lower ungraded",*sums)
    print("PASS")
