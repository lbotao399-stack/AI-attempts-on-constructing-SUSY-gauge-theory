"""Exact rational logical example; no physical lattice model."""
from fractions import Fraction as F
from itertools import permutations, combinations
from math import prod

def tr(A): return list(map(list,zip(*A)))
def mm(A,B): return [[sum(x*y for x,y in zip(a,b)) for b in tr(B)] for a in A]
def scale(A,s): return [[s*x for x in r] for r in A]
def det(A):
    n=len(A); ans=F(0)
    for p in permutations(range(n)):
        inv=sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))
        ans+=(-1)**inv*prod(A[i][p[i]] for i in range(n))
    return ans
def coefs(A):
    return [sum((det([[A[i][j] for j in I] for i in I])
                 for I in combinations(range(len(A)),k)),F(0))
            for k in range(len(A)+1)]
def cov(R,K): return scale(mm(mm(R,K),tr(R)),F(1,2))
def block(K1,K2):
    return [r+[F(0),F(0)] for r in K1]+[[F(0),F(0)]+r for r in K2]
def invblock(mu,t): return scale([[mu,-t],[t,mu]],1/(mu*mu+t*t))

B0=[[F(1),F(0),F(1),F(0)],[F(0),F(1),F(0),F(1)]]
for n in (2,3,4,5,8,10,16,20,32,50,64):
    mu=F(1,n**4); c=F(1,n**3); t1=c; t2=-c-mu*mu; q=c*c
    T=block([[F(0),t1],[-t1,F(0)]],[[F(0),t2],[-t2,F(0)]])
    K=block(invblock(mu,t1),invblock(mu,t2))
    H=cov(B0,K); r,s=H[0]
    assert H==[[r,s],[-s,r]]
    p=r*r+s*s
    old=coefs(H); dup=coefs(cov(B0+B0,K))
    deriv=coefs(cov(B0+mm(B0,T),K))
    assert old==[1,2*r,p]
    assert dup==[1,4*r,4*p,0,0]
    assert all(z>=0 for z in deriv)
    assert 1-q+q*sum(old)<=5
    assert q*sum(old[1::2])<=2*mu
    assert q*sum(dup[1::2])<=4*mu
    assert q*sum(deriv[1::2])<=20*mu
    tc=(t1+t2)/2
    # Canonical same-chirality paired row, height packet 1, projected into C.
    diagonal=mu/(4*(mu*mu+tc*tc))
    weighted=q*p*diagonal
    # q p / (4 mu) asymptotes n²/4; conservative exact lower n²/32.
    assert weighted>=F(n*n,32)
    print(f"n={n:2d}: positive moments PASS; weighted cell >= {n*n}/32, exact={float(weighted):.9g}")
