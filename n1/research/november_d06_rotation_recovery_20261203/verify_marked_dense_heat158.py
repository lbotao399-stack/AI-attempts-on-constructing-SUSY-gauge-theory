"""Rational checks: fixed-Hilbert conditional derivative and ordered Duhamel algebra."""
from fractions import Fraction as F
from hashlib import sha1
from itertools import product
from math import factorial
from pathlib import Path
import sys

PINS={
    "clip_entropy134.md":"910b34a068585baa255d1135b4571d86ac7204f4",
    "mask_gap154.md":"199289fca28db4431575d9f1cfdf02c29449ab5c",
    "relative_dense_heat157.md":"c20b65dc98efb3ad37268d173e7770dd4aedcece",
    "marked_bank_ward157.md":"0e060b7cdae5668324396f0f1dc502453fe51694",
    "dense_band155.md":"cd8ef5f8d6d56e4bbf554d1a854f0a78a964e82d",
}
roots=list(map(Path,sys.argv[1:])) or [Path.cwd()]
for f,h in PINS.items():
    p=next(p/f for p in roots if (p/f).is_file())
    data=p.read_bytes()
    assert sha1(f"blob {len(data)}\0".encode()+data).hexdigest()==h, f

states=list(product([-1,1],repeat=2))
n=len(states)
def both(a,b): return zip(a,b)
def combine(a,b,c): return [[c(x,y) for x,y in both(u,v)] for u,v in both(a,b)]
def add(a,b): return combine(a,b,lambda x,y:x+y)
def sub(a,b): return combine(a,b,lambda x,y:x-y)
def scl(k,a): return [[k*x for x in u] for u in a]
def mult(a,b):
    return [[sum(x*y for x,y in both(u,v)) for v in zip(*b)] for u in a]
def diag(v): return [[F(i==j)*v[i] for j in range(n)] for i in range(n)]
def vec(a,v): return [sum(x*y for x,y in both(u,v)) for u in a]
def mean(w,v): return sum(x*y for x,y in both(w,v))
I=diag([1]*n)
Z0=diag([0]*n)

def projection(w,j):
    return [[F(x[j]==y[j])*w[b]/sum(w[c] for c,z in enumerate(states) if z[j]==x[j])
             for b,y in enumerate(states)] for x in states]

def project_derive(w,q,j):
    P=projection(w,j)
    held=vec(P,q)
    D=sub(I,P)
    X=diag([a-b for a,b in both(q,held)])
    M=diag(q)
    # w_s entries 1+s*q, sqrt entries 1+s*q/2, held inverse 1-s*P q.
    exact=[[P[i][j]*(q[i]/2+q[j]/2-held[i]) for j in range(n)] for i in range(n)]
    assert exact==scl(F(1,2),add(mult(X,P),mult(P,X)))
    assert mult(mult(P,exact),P)==Z0==mult(mult(D,exact),D)
    assert exact==sub(scl(F(1,2),add(mult(D,M),mult(M,D))),mult(mult(D,M),D))
    assert mult(P,P)==P
    return P,exact

checks=0
coeff=0
for i in range(1,10):
    for j in range(1,9):
        raw=[F(i+1),F(j+2),F(i*j+1),F(i+2*j)]
        w=[x/sum(raw) for x in raw]
        q=[F(1,3), F(i-j,4), F(3), F(-2,7)]
        q=[v-mean(w,q) for v in q]
        P0,d0=project_derive(w,q,0)
        P1,d1=project_derive(w,q,1)
        A=sub(I,scl(F(1,2),add(P0,P1)))
        J=scl(F(1,2),add(d0,d1))
        assert mult(A,J)!=mult(J,A)
        # Exact terms of d_s exp(-(A-s J)t) and of the Duhamel integral.
        powers=[I]
        derivs=[Z0]
        for k in range(1,10):
            powers.append(mult(powers[-1],A))
            derivs.append(sub(mult(derivs[-1],A),mult(powers[-2],J)))
            base=Z0
            for a in range(k):
                base=add(base,mult(mult(powers[a],J),powers[k-1-a]))
            assert scl(F((-1)**k,factorial(k)),derivs[-1])==scl(F((-1)**(k-1),factorial(k)),base)
            coeff+=1
        checks+=2

slow_checks=0
for r,k in product(range(3,48),map(F,[1,2,5])):
    e=F(1,r)
    m=[F(x!=y) for x,y in states]
    w=[e/2 if b else (1-e)/2 for b in m]
    slow=[F(x+y,2) for x,y in states]
    q=[k*(b-e) for b in m]
    Ps=[project_derive(w,q,i) for i in range(2)]
    assert all(vec(P,[z*z for z in q])==[k*k*e*(1-e)]*n for P,d in Ps)
    A=sub(I,scl(F(1,2),add(Ps[0][0],Ps[1][0])))
    dA=scl(F(-1,2),add(Ps[0][1],Ps[1][1]))
    assert vec(A,slow)==[e*z for z in slow]
    assert vec(dA,slow)==[k*e*(1-e)*z for z in slow]
    assert mean(w,[x*x for x in slow])==1-e
    assert k*e*(1-e)/e==k*(1-e)
    slow_checks+=1
print(f"PASS: {len(PINS)} immutable source pins, {checks} exact conjugated mask derivatives,"
      f" {coeff} ordered Duhamel coefficients, {slow_checks} exact normalized slow two-bit cases")
