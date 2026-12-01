"""Exact finite nilpotent Gaussian quadratic update, complete polynomial checks."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb
from itertools import product

# Four even square-zero monomials on distinct pairs of external odd tags.
# Algebra coefficients are exact rationals, source exponents bit masks.
def add(*xs):
    z={}
    for x in xs:
        for k,v in x.items():
            z[k]=z.get(k,F(0))+v
            if not z[k]:del z[k]
    return z
def sc(x,s):return {k:v*s for k,v in x.items() if v*s}
def mul(*xs):
    z={0:F(1)}
    for x in xs:
        z=add(*[{a|b:u*v} for a,u in z.items() for b,v in x.items() if not a&b])
    return z
ONE={0:F(1)}
def exp(x):
    z,t=ONE,ONE
    for j in range(1,5):
        t=sc(mul(t,x),F(1,j));z=add(z,t)
    return z
def mm(A,B):
    n=len(A)
    return [[add(*(mul(A[i][k],B[k][j]) for k in range(n))) for j in range(n)] for i in range(n)]
def trans(A):return [list(r) for r in zip(*A)]
def mv(A,x):return [add(*(mul(a,b) for a,b in zip(r,x))) for r in A]
def tr(A):return add(*(r[i] for i,r in enumerate(A)))
def madd(A,B):return [[add(a,b) for a,b in zip(r,s)] for r,s in zip(A,B)]
def msc(A,s):return [[sc(a,s) for a in r] for r in A]
def eye(n):return [[ONE if i==j else {} for j in range(n)] for i in range(n)]

# Scalar polynomial with coefficient in above finite even source ring.
# A map from multiindex to a source-ring polynomial.
def p_add(*xs):
    z={}
    for x in xs:
        for k,v in x.items():
            z[k]=add(z.get(k,{}),v)
            if not z[k]:del z[k]
    return z
def p_mul(n,*xs):
    z={(0,)*n:ONE}
    for x in xs:
        z=p_add(*[{tuple(a+b for a,b in zip(i,j)):mul(u,v)}
                  for i,u in z.items() for j,v in x.items()])
    return z
def p_sc(x,s):return {k:sc(v,s) for k,v in x.items() if sc(v,s)}
def p_exp(x,n):
    z=t={(0,)*n:ONE}
    for j in range(1,5):
        t=p_sc(p_mul(n,t,x),F(1,j));z=p_add(z,t)
    return z
def p_const(c,n):return {(0,)*n:c} if c else {}
def p_pow(x,k,n):
    z=p_const(ONE,n)
    for _ in range(k):z=p_mul(n,z,x)
    return z
def p_subst(P,V,n):
    return p_add(*(p_mul(n,p_const(c,n),*(p_pow(v,k,n) for v,k in zip(V,ks))) for ks,c in P.items()))

def gm(C,n):
    @lru_cache(None)
    def f(slots):
        if not slots:return F(1)
        if len(slots)%2:return F(0)
        return sum(C[slots[0]][slots[j]]*f(slots[1:j]+slots[j+1:]) for j in range(1,len(slots)))
    def get(P):
        return add(*(sc(c,f(tuple(i for i,k in enumerate(ks) for _ in range(k))))
                     for ks,c in P.items()))
    return get

count=singular=0
for n in (1,2):
    for salt in range(48):
        # rational L L^T with explicit rank defects on half the cases.
        rank=n if salt%2 else n-1
        L=[[F((i+2*j+salt)%5-2,3) for j in range(rank)] for i in range(n)]
        C=[[sum((a*b for a,b in zip(L[i],L[j])),F(0)) for j in range(n)] for i in range(n)]
        if rank==n:
            C=[[q+F(i==j,3) for j,q in enumerate(r)] for i,r in enumerate(C)]
        else:singular+=1
        Cp=[[{0:q} if q else {} for q in r] for r in C]
        B=[[{} for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(i,n):
                B[i][j]=B[j][i]=add({1<<((i+j+salt)%4):F(1+(i+j)%3,7)},
                                    {1<<((i+2*j+salt+1)%4):F(-1,9)})
        mlin=[{1<<((i+salt+1)%4):F(2+i,11)} for i in range(n)]
        k={1<<((salt+3)%4):F(1,13)}
        T=mm(Cp,B)
        inv=S=eye(n)
        A=eye(n);log={}
        for j in range(1,5):
            A=mm(A,T)
            inv=madd(inv,A)
            S=madd(S,msc(A,F(comb(2*j,j),4**j)))
            log=add(log,sc(tr(A),F(1,2*j))) # -1/2 log(I-T)
        Cnew=mm(inv,Cp)
        assert mm(mm(S,Cp),trans(S))==Cnew
        mean=mv(Cnew,mlin)
        lcl=add(*(mul(a,b) for a,b in zip(mlin,mean)))
        N=exp(add(k,log,sc(lcl,F(1,2))))
        Y=[{tuple(int(i==j) for j in range(n)):ONE} for i in range(n)]
        E=p_add(p_const(k,n),*(p_mul(n,p_const(a,n),y) for a,y in zip(mlin,Y)),
             *(p_sc(p_mul(n,p_const(B[i][j],n),Y[i],Y[j]),F(1,2))
               for i in range(n) for j in range(n)))
        left=e0=gm(C,n)
        assert left(p_exp(E,n))==N
        sy=[p_add(p_const(mean[i],n),*(p_mul(n,p_const(S[i][j],n),Y[j]) for j in range(n))) for i in range(n)]
        probes=[p_const(ONE,n)]
        for ks in product(range(4),repeat=n):
            probes.append(p_mul(n,p_const({1<<(sum(ks)%4):F(2,3)},n),
                                *(p_pow(y,d,n) for y,d in zip(Y,ks))))
        for P in probes:
            lhs=left(p_mul(n,p_exp(E,n),P))
            rhs=mul(N,left(p_subst(P,sy,n)))
            assert lhs==rhs
            count+=1

reserve=0
for n,d,m,R in product(range(0,60),[F(0),F(1,7),F(4),F(100)],[F(0),F(3),F(100)],[F(1),F(10)]):
    D=d*R+m
    rh=8*(1+n)*(1+d+m)*R
    assert 2*D/rh<=F(1,4*(1+n))
    assert (1-2*D/rh)**n>=F(3,4)
    reserve+=1
assert -F(3,2)+18*F(1,100)==-F(33,25)
print("PASS exact quadratic normalized moments",count,"singular covariance cases",singular,"enlarged radius controls",reserve)
