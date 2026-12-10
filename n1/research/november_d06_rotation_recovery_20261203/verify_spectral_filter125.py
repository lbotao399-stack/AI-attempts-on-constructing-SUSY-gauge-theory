"""Finite exact checks; no use of fitted energies or randomized tolerances."""
from fractions import Fraction as F
from math import comb
def mul(p,q):
    z=[0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q): z[i+j]+=a*b
    return z
def builder(m,L,U):
    p=[0]*(m+1)
    for s in range(L,U+1):
        for j in range(m-s+1):
            p[s+j]+=comb(m,s)*comb(m-s,j)*(-1)**j
    return p,mul(p,p)
def val(p,x):
    r=F(0)
    for c in reversed(p): r=r*x+c
    return r
def bval(m,L,U,x):
    return sum(comb(m,s)*x**s*(1-x)**(m-s) for s in range(L,U+1))
nt=0; nb=0
for m in (5,8,12,19):
    L=(m+3)//4; U=3*m//4; p,p2=builder(m,L,U)
    assert sum(map(abs,p))<=3**m and sum(map(abs,p2))<=9**m
    assert all(a==0 for a in p2[:2*L]); assert sum(p2)==0
    for x in (F(3,8),F(1,2),F(1,77),F(70,71),F(2),F(3,2)):
        assert val(p,x)==bval(m,L,U,x)
        assert val(p,x)**2==val(p2,x)
        nb+=1
    for d in (2,3):
        N=6*m*d+7
        lam=[F(1),F(11,12),F(11,12),F(4,5)]
        Q=[[2,-1,4,3],[-1,3,2,-4],[4,2,1,3],[3,-4,3,1]]
        Z=sum(z**N for z in lam)
        # Literal finite true transfer with a noncommuting mass and an equal
        # eigenvalue pair; no reaching into diagonal contacts in the filtered sum.
        def C(t):
            return sum(li**(N-t)*lj**t*Q[i][j]**2 for i,li in enumerate(lam) for j,lj in enumerate(lam))/Z
        direct=sum((a*C(j*d) for j,a in enumerate(p2) if a),F(0))
        forward=F(0); returned=F(0)
        for i,li in enumerate(lam):
            for j,lj in enumerate(lam):
                if lj>=li:continue
                q=lj/li; w=li**N*Q[i][j]**2/Z
                forward+=w*val(p,q**d)**2
                returned+=w*q**N*val(p,q**(-d))**2
        assert direct==forward+returned and returned>0
        nt+=1
m=192; L=m//4; U=3*m//4; p,_=builder(m,L,U)
# Fixed guard test, not an assertion of an asymptotic rate from fixed m.
for x in (F(3,8), F(1,2), F(5,8)):
    assert val(p,x)**2>F(997,1000)
for x in (F(1,50), F(1,8), F(7,8), F(49,50)):
    assert val(p,x)**2<F(1,10**10)
# The raw reciprocal-argument polynomial can greatly exceed 1; genuine
# thermal return is still tiny where N/W^-1 has adequate headroom.
assert abs(val(p,F(2)))>10**40
for q in (F(1,4),F(1,2),F(11,12),F(9999,10000)):
    assert q**5000*val(p,1/q)**2<F(1,10**25)
print(f"{nt} exact noncommuting finite thermal filters incl eigenvalue ties and nonzero returns; {nb} Bernstein/monomial evaluations; plateau, exterior and reciprocal-tail controls: passed.")
