"""Supplemental exact rational polynomial algebra checks, not an
approximation of a Schwartz seminorm or proof of the physical continuum.
Monomial coefficients are manipulated without floating-point arithmetic.
"""
from fractions import Fraction as Q
from random import Random
from itertools import product
rng=Random(20261230)
def add(P,Q_):
    out=P.copy()
    for m,c in Q_.items():
        out[m]=out.get(m,Q(0))+c
    return {m:c for m,c in out.items() if c}
def scale(P,c):
    return {m:c*a for m,a in P.items() if c*a}
def diff(P,d):
    out={}
    for m,c in P.items():
        for i, n in enumerate(m):
            if n and d[i]:
                k=list(m); k[i]-=1; k=tuple(k)
                out[k]=out.get(k,Q(0))+c*n*d[i]
    return {m:c for m,c in out.items() if c}
def tensor(P,Q_):
    out={}
    for m,c in P.items():
        for n,b in Q_.items():
            out[m+n]=out.get(m+n,Q(0))+c*b
    return {m:c for m,c in out.items() if c}
def eval_(P,x):
    out=Q(0)
    for m,c in P.items():
        a=c
        for xi,n in zip(x,m):
            a*=xi**n
        out+=a
    return out
def shift_first(P,x,d):
    # exact degree-one coefficient of P(x-t d), product of linear
    # truncations using a direction-independent multiplication rule.
    s=Q(0)
    for m,c in P.items():
        p,q=c,Q(0)
        for xi,di,n in zip(x,d,m):
            for _ in range(n):
                p,q=p*xi,q*xi-p*di
        s+=q
    return s
def pol(k):
    return {tuple(rng.randrange(3) for _ in range(4*k)):Q(rng.randrange(1,6),rng.randrange(1,5)) for _ in range(3)}
checks=0;kills=set()
for k,l in product(range(4),repeat=2):
    for seed in range(30):
        P,Q_=pol(k),pol(l)
        d=[Q(rng.randrange(-3,4),rng.randrange(1,4)) for _ in range(4)]
        x=[Q(rng.randrange(-4,5),rng.randrange(1,4)) for _ in range(4*(k+l))]
        A=tensor(P,Q_)
        D=diff(A,d*(k+l))
        L=add(tensor(diff(P,d*k),Q_),tensor(P,diff(Q_,d*l)))
        assert D==L
        assert shift_first(A,x,d*(k+l))==-eval_(D,x)
        sumD={}
        for j in range(k+l):
            one=[Q(0)]*(4*(k+l))
            one[4*j:4*j+4]=d
            sumD=add(sumD,diff(A,one))
        assert sumD==D
        # Check two-direction mixed partial as exact polynomials only.
        e=[Q(rng.randrange(-3,4)) for _ in range(4)]
        assert diff(D,e*(k+l))==diff(diff(A,e*(k+l)),d*(k+l))
        checks+=4
        if D!=tensor(diff(P,d*k),Q_):kills.add('omitted second Leibniz term')
        if shift_first(A,x,d*(k+l))!=eval_(D,x):kills.add('translation derivative sign')
        if k+l>1 and D!=diff(A,d+[Q(0)]*(4*(k+l-1))):kills.add('only first insertion')
        if eval_(D,x): 
            # Momentum -i times the negative shift derivative = +i*D.
            exact_imag=-shift_first(A,x,d*(k+l))
            assert exact_imag==eval_(D,x)
            if -exact_imag!=eval_(D,x):kills.add('momentum sign')
            checks+=1
assert len(kills)==4,kills
print(f'PASS: {checks} exact polynomial identities incl. empty factors; 4 mutants killed')
