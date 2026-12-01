"""Rational return kernel on compact 4^4 thermal Wilson scalar stencil."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
N=4; zero=(0,)*4
I=(1,1,1)
# Fund. exp(pi T_1) on one link, whose adjoint is a diagonal rotation.
special=((1,0,0,0),1)
def step(x,i,s):
    return tuple((v+s*(j==i))%N for j,v in enumerate(x))
def roll(signed, color, nstep):
    a={zero:F(1)}
    for _ in range(nstep):
        b=defaultdict(F)
        for x,q in a.items():
            b[x]+=q/2
            for i in range(4):
                for s in (-1,1):
                    y=step(x,i,s); base=x if s==1 else y
                    edge=(base,i)
                    sig=-1 if signed and i==0 and base[0]==N-1 else 1
                    adj=(1,-1,-1) if signed and edge==special else I
                    b[y]+=q*sig*adj[color]/16
        a=b
    return a
sin2=[F(0),F(1,2),F(1),F(1,2)]
frequencies=tuple(product(range(N),repeat=4))
for k in (1,2,4):
    ref=roll(False,0,2*k)
    fourier=sum((1-sum(sin2[j] for j in q)/4)**(2*k) for q in frequencies)/N**4
    assert fourier==ref[zero]
    for c in range(3):
        cov=roll(True,c,2*k)
        assert all(abs(v)<=ref[x] for x,v in cov.items())
ref=roll(False,0,8)
gamma,zeta=F(1,4),F(1,16)
C=(1-zeta/8)**(-8)*ref[zero]
threshold=(1-zeta/gamma)/C
assert threshold>1 and threshold<256
print("PASS thermal signed/rotated returns, exact unsigned Fourier return",ref[zero],
      "integer bad-site floor", (threshold.numerator+threshold.denominator-1)//threshold.denominator)
