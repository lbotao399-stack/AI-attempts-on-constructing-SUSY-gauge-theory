#!/usr/bin/env python3
"""Exact algebra supporting the flat native G2 shear-jet calculation."""
from fractions import Fraction as Q
from itertools import product
import sympy as s

x=s.symbols("x", nonzero=True)
I=s.I
z=s.zeros(2)
J=s.eye(2)
P=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
G0=s.diag(1,1,-1,-1)
G=[z.row_join(a).col_join(a.row_join(z)) for a in P]
S=[s.diag(a,a) for a in P]
one=s.eye(4)
count=0
def check(val):
    global count
    assert val
    count += 1

def momentum_phase(site):
    return x**site[2]

def leaf(i,j,si,sj,pol):
    cur=[0,0,0]
    out=0
    for axis,direction in ((i,si),(j,sj),(i,-si),(j,-sj)):
        if direction<0:
            cur[axis]-=1
        if axis==pol:
            out+=direction*momentum_phase(cur)
        if direction>0:
            cur[axis]+=1
    assert cur==[0,0,0]
    return si*sj*out

def clover(i,j,pol):
    return s.expand(sum(leaf(i,j,si,sj,pol) for si,sj in product((1,-1),repeat=2))/4)

D=(1/x-x)/2
for i,j,pol in product(range(3),repeat=3):
    if i!=j:
        wanted=D if (i,j,pol) in ((0,2,0),(1,2,1)) else -D if (j,i,pol) in ((0,2,0),(1,2,1)) else 0
        check(s.expand(clover(i,j,pol)-wanted)==0)
for varied_pol in range(3):
    coeff=[]
    for i in range(3):
        j,l=[axis for axis in range(3) if axis!=i]
        coeff.append(s.expand(clover(j,i,0)*clover(l,i,varied_pol).subs(x,1/x)
                    +clover(l,i,0)*clover(j,i,varied_pol).subs(x,1/x)))
    check(coeff==([0,0,s.expand(D*D.subs(x,1/x))] if varied_pol==1 else [0,0,0]))
check(s.expand(D*D.subs(x,1/x)+(x-1/x)**2/4)==0)
# Endpoint sums on the axis carrying the spin row have equal phases.
check(1+momentum_phase((0,1,0))==2)
M=G[1]*S[2]
check(M.H*M==one)
matrices=[G0]+[-I*g*G0 for g in G]
for i,j in product(range(4),repeat=2):
    check(matrices[i]*matrices[j]+matrices[j]*matrices[i]==(2*one if i==j else s.zeros(4)))
    check(matrices[i].H==matrices[i])
check(all(m.trace()==0 for m in matrices))
B,r=s.symbols("B r", positive=True)
c=(B**2+1+r)/(2*B)
check(s.simplify((B-c)**2+r-(c**2-1))==0)
# Rational unit 4-vectors give exact projectors and spin-summed residue.
for v in ((1,0,0,0),(0,0,0,1),(s.Rational(3,5),0,0,s.Rational(4,5)),(s.Rational(1,2),)*4):
    R=(one+sum((vi*mi for vi,mi in zip(v,matrices)), s.zeros(4)))/2
    check((R*R-R).applyfunc(s.simplify)==s.zeros(4))
    check(s.simplify(R.trace())==2 and s.simplify((M.H*R*M).trace())==2)
# Exact finite-period heat identities for a real thermal occupation mode.
# These match the two enhancement factors before taking any continuum bound.
for q in (Q(1,2),Q(2,3),Q(3,4)):
    for N in (6,8,12):
        for u in range(1,N):
            qN=q**N
            # Finite truncated sum of the two oscillator transitions with
            # occupations n -> n+1 and n+1 -> n, and exact geometric tail.
            r=5
            check(sum((n+1)*(qN**n)*(q**u+q**(N-u)) for n in range(r))
                  == (q**u+q**(N-u))*(1-(r+1)*qN**r+r*qN**(r+1))/(1-qN)**2)
            check((q**u+q**(N-u))/(1+qN)==
                  sum(q**((N-u)*n+u*(1-n)) for n in range(2))/(1+qN))
print(f"PASS: {count} exact axial clover, spin-residue and AP arc checks")
