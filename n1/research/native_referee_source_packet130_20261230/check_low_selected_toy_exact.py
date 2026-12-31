"""Exact finite quaternionic toy obstruction, not actual Wilson gauge law."""
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache
def eye(n): return [[F(i==j) for j in range(n)] for i in range(n)]
def trans(a): return list(map(list,zip(*a)))
def mul(a,b): return [[sum(x*y for x,y in zip(r,c)) for c in zip(*b)] for r in a]
def add(a,b): return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]
def scale(c,a): return [[c*x for x in r] for r in a]
def sub(a,b): return add(a,scale(-1,b))
def pf(a):
    if not a: return F(1)
    assert len(a)%2==0
    return sum((-1)**(j+1)*a[0][j]*pf([[a[k][l] for l in range(1,len(a)) if l!=j] for k in range(1,len(a)) if k!=j]) for j in range(1,len(a)))
def norm_sq_coeff(a,p0):
    n=len(a)
    return p0*p0*sum(pf([[a[i][j] for j in I] for i in I])**2 for r in range(0,n+1,2) for I in combinations(range(n),r))
J=[[F(x) for x in row] for row in [[0,1,0,0],[-1,0,0,0],[0,0,0,1],[0,0,-1,0]]]
chir=[[F(x) for x in row] for row in [[1,0,0,0],[0,1,0,0],[0,0,-1,0],[0,0,0,-1]]]
C=scale(-1,mul(J,chir))
for n in [2,3,5,10,20,50]:
    a=F(1,n*n); h=F(n); k=F(n**3); delta=h**-2; q=a
    K=[[F(x) for x in row] for row in [[0,0,k,0],[0,0,0,k],[-k,0,0,0],[0,-k,0,0]]]
    assert trans(K)==scale(-1,K) and mul(K,J)==mul(J,K) and mul(chir,K)==scale(-1,mul(K,chir))
    D=scale(1/(1+k*k),sub(eye(4),K))
    p0=1/(1+k*k)
    assert mul(add(eye(4),K),D)==eye(4)
    assert mul(trans(D),D)==scale(p0,eye(4))
    assert add(trans(D),D)==scale(2,mul(trans(D),D))
    assert pf(mul(C,D))/pf(C)==p0
    H=mul(K,trans(C))
    assert trans(H)==scale(-1,H)
    # Literal rectangular output B plus appended fine Kramers rows;
    # t,s=0 or1 are the added directional mass weights.
    pos={}
    for t in [0,1]:
      for s in [0,1]:
        R=scale(F(1,n),eye(4))
        if t: R+=eye(4)[:2]
        if s: R+=eye(4)[2:]
        HR=mul(mul(R,H),trans(R))
        p=p0*(1+(a+t)*(a+s)*k*k)
        assert norm_sq_coeff(HR,p0)==p*p
        pos[t,s]=p
    assert pos[1,0]-pos[0,0]==p0*a*k*k
    assert pos[0,1]-pos[0,0]==p0*a*k*k
    assert pos[1,1]-pos[1,0]-pos[0,1]+pos[0,0]==p0*k*k
    HB=scale(a,H)
    assert abs(p0*pf(HB))==p0*h*h
    assert norm_sq_coeff(HB,p0)==(p0*(1+h*h))**2
    # Genuine source-weighted common probability μ; E0 law after p0 weighting.
    den=delta/p0+1-delta
    muL=(delta/p0)/den; muH=(1-delta)/den
    Z=muL*p0+muH
    assert muL+muH==1 and muL*p0/Z==delta and muH/Z==1-delta
    # Actual named abstract bounds and nonvanishing deleted degree4 coefficient.
    assert q*delta*4*a*k*k==4
    assert delta*4*h==F(4,n)
    assert muL*pos[0,0]/Z+muH/Z==2
    assert q*muL*((pos[1,0]-pos[0,0])+(pos[0,1]-pos[0,0]))/Z==2
    assert q*q*muL*(pos[1,1]-pos[1,0]-pos[0,1]+pos[0,0])/Z==1
    assert muL*abs(p0*pf(HB))/Z==1
    assert p0 <= a**3
    print(f'PASS n={n} low two-row={F(4,n)} full norm=2 one-pair=2 two-pair=1 deleted quartic=1')
