"""Exact rational regression of finite thermal cone comparison; not a Wilson sample."""
from fractions import Fraction as F
from math import prod

# Slack majorant h<=3*(1-q), h>=1-q when q>=1/3, maintained analytically.
nodes = tuple(map(F, [1,2,3])) + (F(3,2),F(5,2),F(7,2))
m=len(nodes); d=1
def Psi(s,v):
    return prod((Z-v)/(s+Z) for Z in nodes)/(s+v)
def hole(q,N,W):
    tau=1-q;s=tau**2/q
    x=W**2;y=x*(4-x)
    return (1-q**N)*(1-q**2)/q**(d+1)*(Psi(s,x)-Psi(s,y))
cases=0
for den in (12,24,35):
    for j in range((den+2)//3,den):
        q=F(j,den);t=1-q;s=t*t/q
        for W in map(F,('1/4','1/7','1/20','1/80')):
            x=W*W;y=x*(4-x)
            pxy=(Psi(s,x)-Psi(s,y))
            p_y=Psi(s,y)*(s+y)
            assert p_y>=F(1,4)**m
            assert pxy>=p_y*(y-x)/((s+x)*(s+y))
            for N in (8,32,128):
                U=3*t*W**4/(t*t+x)**2
                L=(1-q**N)*U
                f=hole(q,N,W)
                assert L<=24*4**m*W**2*f
                cases+=1
# Pointwise dropping 1-q^N has no universal W² comparison. Lower h weight
# by t W^4/(3t+W)^4, since t<=h<=3t. Not a native Wilson counterexample.
# Rational x,y here obey the exact double-angle relation, not a finite native-grid claim.
endpoint=0
for N in (8,16,32,64):
    tau=F(1,N**3);q=1-tau;W=F(1,N)
    l=tau*W**4/(3*tau+W)**4
    f=hole(q,N,W)
    assert l/(W**2*f)>= F(N*N,16)
    assert (1-q**N) <= N*tau
    endpoint+=1
print(f"PASS: {cases} exact rational two-arc cone-majorant comparisons; {endpoint} unweighted subthermal vetoes")
