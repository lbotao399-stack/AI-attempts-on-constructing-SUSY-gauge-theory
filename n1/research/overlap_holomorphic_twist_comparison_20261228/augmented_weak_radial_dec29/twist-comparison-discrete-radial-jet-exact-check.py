from itertools import product, combinations
from math import factorial, prod
import random
import sympy as s
rng=random.Random(1987)
checks=0
def indices(d,m):
    return [a for a in product(range(m+1),repeat=d) if sum(a)<=m]
def b(x,k):
    return prod((x-j) for j in range(k))/factorial(k) if k else s.Integer(1)
def bmon(xs,a): return prod(b(x,k) for x,k in zip(xs,a))
def mono(xs,a): return prod(x**k for x,k in zip(xs,a))/prod(factorial(k) for k in a)
def D(f,x): return s.expand(f.subs(x,x+1)-f)
def dt(f,xs,a):
    for x,k in zip(xs,a):
        for _ in range(k): f=D(f,x)
    return f
def nr(f,xs,a): return dt(f,xs,a).subs(dict.fromkeys(xs,0))
def assert0(f):
    global checks
    assert s.expand(f)==0,s.expand(f)
    checks+=1
def curl(A,xs,der):
    return {(i,j):s.expand(der(A[j],xs[i])-der(A[i],xs[j])) for i,j in combinations(range(len(xs)),2)}
def lift_edge(f,x):
    return s.integrate(s.expand(f.subs(x,x+s.Symbol('u'))),(s.Symbol('u'),0,1))
def inv_edge(f,x,N):
    out=0
    q=f
    for _ in range(N+1):
        out+=q
        q=s.expand(q-lift_edge(q,x))
    assert0(q)
    return s.expand(out)
for d in (2,3,4):
    xs=s.symbols('x:'+str(d))
    for trial in range(1 if d==4 else 3):
        A=[s.expand(sum(rng.randrange(-5,6)*prod(x**k for x,k in zip(xs,a)) for a in indices(d,4))) for i in range(d)]
        F=curl(A,xs,D)
        for m in range(4):
            Fbin={ij:{a:nr(f,xs,a) for a in indices(d,m)} for ij,f in F.items()}
            J={ij:s.expand(sum(c*bmon(xs,a) for a,c in dd.items())) for ij,dd in Fbin.items()}
            FP={ij:s.expand(sum(c*mono(xs,a) for a,c in dd.items())) for ij,dd in Fbin.items()}
            for i,j,k in combinations(range(d),3):
                assert0(D(J[j,k],xs[i])-D(J[i,k],xs[j])+D(J[i,j],xs[k]))
                assert0(s.diff(FP[j,k],xs[i])-s.diff(FP[i,k],xs[j])+s.diff(FP[i,j],xs[k]))
            PC=[s.Integer(0)]*d
            for (i,j),v in FP.items():
                for a,c in s.Poly(v,*xs).terms():
                    mon=c*prod(x**k for x,k in zip(xs,a))
                    PC[j]+=xs[i]*mon/(sum(a)+2)
                    PC[i]-=xs[j]*mon/(sum(a)+2)
            PC=list(map(s.expand,PC))
            for ij,f in curl(PC,xs,s.diff).items(): assert0(f-FP[ij])
            AD=[]
            for f in PC:
                AD.append(s.expand(sum(c*prod(factorial(k) for k in a)*bmon(xs,a) for a,c in s.Poly(f,*xs).terms())))
            for ij,f in curl(AD,xs,D).items(): assert0(f-J[ij])
            AC=[inv_edge(AD[i],xs[i],m+1) for i in range(d)]
            for i in range(d): assert0(lift_edge(AC[i],xs[i])-AD[i])
            tx=s.Symbol('t')
            phi=s.integrate(s.expand(sum(xs[i]*AC[i].subs({x:tx*x for x in xs},simultaneous=True) for i in range(d))),(tx,0,1))
            AR=[s.expand(AC[i]-s.diff(phi,xs[i])) for i in range(d)]
            assert0(sum(x*a for x,a in zip(xs,AR)))
            AD2=[s.expand(lift_edge(AR[i],xs[i])) for i in range(d)]
            for ij,f in curl(AD2,xs,D).items(): assert0(f-J[ij])
print('exact radial discrete test checks',checks,'PASS')
