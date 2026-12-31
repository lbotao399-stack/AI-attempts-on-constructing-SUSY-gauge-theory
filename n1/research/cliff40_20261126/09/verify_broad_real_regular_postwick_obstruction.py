"""Exact rational finite checks of joint skew Wick/trace ratio and saturated tags.

The actual source pins, metric estimates and complex-analytic phase proof are
the written argument; these are signed finite-algebra controls, not simulation.
"""
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache

def sign(a,b):
    return -1 if sum((b&((1<<i)-1)).bit_count()
                     for i in range(a.bit_length()) if a>>i&1)%2 else 1

def add(x,y):
    z=x.copy()
    for k,v in y.items():
        z[k]=z.get(k,F(0))+v
        if not z[k]: del z[k]
    return z

def scale(x,b): return {k:v*b for k,v in x.items() if v*b}
def mul(x,y):
    z={}
    for a,u in x.items():
        for b,v in y.items():
            if a&b==0: z=add(z,{a|b:u*v*sign(a,b)})
    return z
ONE={0:F(1)}
def exp(x,n):
    z,t=ONE,ONE
    for j in range(1,n+1):
        t=scale(mul(t,x),F(1,j));z=add(z,t)
    return z

def invmat(A):
    n=len(A)
    a=[r.copy()+[F(i==j) for j in range(n)] for i,r in enumerate(A)]
    for i in range(n):
        j=next(j for j in range(i,n) if a[j][i]);a[i],a[j]=a[j],a[i]
        v=a[i][i];a[i]=[x/v for x in a[i]]
        for j in range(n):
            if i!=j:
                v=a[j][i];a[j]=[x-v*y for x,y in zip(a[j],a[i])]
    return [r[n:] for r in a]

def mm(A,B):
    n=len(A)
    return [[sum_p(mul(A[i][k],B[k][j]) for k in range(n)) for j in range(n)] for i in range(n)]
def sum_p(xs):
    z={}
    for x in xs:z=add(z,x)
    return z

def pf(A):
    @lru_cache(None)
    def go(S):
        if not S:return ONE
        return sum_p(scale(mul(A[S[0]][S[k]],go(S[1:k]+S[k+1:])),(-1)**(k+1))
                     for k in range(1,len(S)))
    return go(tuple(range(len(A))))

def trace_log(G,D,n):
    P=mm(G,D);A=P
    z={}
    for j in range(1,n+1):
        z=add(z,scale(sum_p(A[i][i] for i in range(len(A))),F((-1)**(j+1),2*j)))
        A=mm(A,P)
    return z

nratio=0
for m in (2,3):
    n=2*m
    for s in range(10):
        G=[[F(0) for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(i+1,n):
                G[i][j]=F(2+s%3,3) if i//2==j//2 else F((i+3*j+s)%5-2,99)
                G[j][i]=-G[i][j]
        A=invmat(G)
        Gp=[[{0:q} if q else {} for q in r] for r in G]
        Ap=[[{0:q} if q else {} for q in r] for r in A]
        # Each D endpoint carries its actual site's source tag (here one
        # scalar slot per tag), exactly the two-tag occupancy of the proof.
        Ds=[]
        for delta in (0,1):
            D=[[{} for _ in range(n)] for _ in range(n)]
            for i in range(n):
                for j in range(i+1,n):
                    q=F(1+s%3+delta,8) if i//2==j//2 else F((i+j+s+delta)%7-3,77)
                    D[i][j]={(1<<i)|(1<<j):q} if q else {}
                    D[j][i]=scale(D[i][j],-1)
            Ds.append(D)
        R=[]
        L=[]
        base=pf(Ap)[0]
        for D in Ds:
            R.append(scale(pf([[add(Ap[i][j],D[i][j]) for j in range(n)] for i in range(n)]),1/base))
            L.append(trace_log(Gp,D,m))
            assert exp(L[-1],m)==R[-1]
        rel=exp(add(L[1],scale(L[0],-1)),m)
        assert mul(rel,R[0])==R[1]
        nratio+=1

def site_mask(a,m):
    return sum(1<<x for x in range(m) if a&(3<<(2*x)))

def full_tags(P,m):
    return sum(3<<(2*x) for x in range(m) if P>>x&1)

def is_connected(chosen,m):
    if not chosen:return False
    seen={0}
    masks=[site_mask(a,m) for a,w in chosen]
    while True:
        next_seen=seen | {j for i in seen for j in range(len(masks)) if masks[i]&masks[j]}
        if next_seen==seen:return len(seen)==len(masks)
        seen=next_seen

npart=nratio_bound=nnonlocal=0
for m in (2,3):
    for salt in range(8):
        ell=[(a,F((a+salt)%5-2,1000)) for a in range(1,1<<(2*m))
             if a.bit_count()%2==0 and site_mask(a,m).bit_count()>1]
        ell=[(a,b) for a,b in ell if b]
        loc=[F(3+x+salt%2,5) for x in range(m)]
        z=ONE
        for i in range(m):z=mul(z,add(ONE,{3<<(2*i):loc[i]}))
        for a,b in ell:z=mul(z,add(ONE,{a:b}))
        W={}
        def go(start,mask,chosen,sgnweight):
            nonlocal_dummy=0
            if chosen:
                P=site_mask(mask,m)
                if mask==full_tags(P,m) and is_connected(chosen,m):
                    denominator=F(1)
                    for i in range(m):
                        if P>>i&1:denominator*=loc[i]
                    W[P]=W.get(P,F(0))+sgnweight/denominator
            for j in range(start,len(ell)):
                a,b=ell[j]
                if not a&mask:go(j+1,mask|a,chosen+[(a,b)],sgnweight*b*sign(mask,a))
        go(0,0,[],F(1))
        @lru_cache(None)
        def gas(S):
            if not S:return F(1)
            x=S&-S
            return gas(S^x)+sum(w*gas(S^P) for P,w in W.items() if P&x and P&S==P)
        for S in range(1<<m):
            d=F(1)
            for i in range(m):
                if S>>i&1:d*=loc[i]
            assert z.get(full_tags(S,m),0)/d==gas(S)
            npart+=1
            assert abs(gas(S))>=F(1,2)**S.bit_count()
            for i in range(m):
                if S>>i&1:
                    assert abs(gas(S)/gas(S^(1<<i))-1)<=F(1,2)
                    nratio_bound+=1
        for i in range(m):
            assert sum(abs(w)*2**P.bit_count() for P,w in W.items() if P>>i&1)<=F(1,8)
            nnonlocal+=1
print("PASS exact Pf/trace ratios",nratio,"saturated partitions",npart,"deletion ratios",nratio_bound,"root controls",nnonlocal)
