from fractions import Fraction as F
from itertools import product
from random import Random
import sympy as S

rng=Random(143)
rt=S.sqrt(2)
v=lambda *x:S.Matrix(x)
q0=v(1,0,0,0)
qi=v(0,1,0,0)
qj=v(0,0,1,0)
for q in (qi,qj,v(0,0,0,1)):
    sp={(0,0):q0,(1,0):(q0+q)/rt,(0,1):(q0-q)/rt,(1,1):-q}
    for x,y in product(range(2),repeat=2):
        a=sp[x,y]
        assert S.simplify(a.dot(a)-1)==0
        assert S.simplify(a.dot(sp[(x+1)%2,y])-1/rt)==0
        assert S.simplify((-1)**x*a.dot(sp[x,(y+1)%2])-1/rt)==0
        # Every cyclic rotation of a face, with its first three signs absorbed,
        # obeys exact equality determining remaining spins from first edge.
        corners=((x,y),((x+1)%2,y),((x+1)%2,(y+1)%2),(x,(y+1)%2))
        signs=(1,(-1)**(x+1),1,(-1)**x)
        for shift in range(4):
            C=corners[shift:]+corners[:shift]; T=signs[shift:]+signs[:shift]
            sign_chain=(1,T[0],T[0]*T[1],T[0]*T[1]*T[2])
            a,b,c,d=[s*sp[z] for s,z in zip(sign_chain,C)]
            assert S.simplify(a+c-rt*b)==S.zeros(4,1)
            assert S.simplify(c-a-rt*d)==S.zeros(4,1)
            assert S.simplify(a.dot(c))==0

# Actual signed center-spin flat sector on even periodic 4x4 transversal:
# exhaustive Ising assignment has at least N/2 unsatisfied bonds.
n=4; N=n*n
edges=[]
for x,y in product(range(n),repeat=2):
    a=x*n+y
    edges += [(a,((x+1)%n)*n+y,0),(a,x*n+(y+1)%n,x%2)]
mini=2*N
for bits in range(2**N):
    bad=sum((((bits>>a)^(bits>>b))&1)!=s for a,b,s in edges)
    mini=min(mini,bad)
assert mini==N//2

# Exact SOS identity on rational S^3 stereographic points.
def unit():
    a=[F(rng.randrange(-5,6),rng.randrange(1,8)) for _ in range(3)]
    A=sum(x*x for x in a)
    return v((1-A)/(1+A),*(2*x/(1+A) for x in a))
for _ in range(100):
    a,b,c,d=[unit() for _ in range(4)]
    score=b.dot(a+c)+d.dot(c-a)
    residual=(a+c-rt*b).dot(a+c-rt*b)+(c-a-rt*d).dot(c-a-rt*d)
    assert S.expand(residual-(8-2*rt*score))==0

# Exact rational incidence budget with all nonnegative quantities.
for _ in range(1000):
    M=rng.randrange(1,50); p=F(rng.randrange(0,11),10)*F(2,M)
    D,Bf,Bn=[rng.randrange(0,50) for _ in range(3)]
    N=rng.randrange(M*D+M*Bf+2*Bn+1)
    lam=F(rng.randrange(0,21),10)
    H=lam*(Bf+p*Bn)
    assert H>=lam*p*(N-M*D)/2

# Gauge-invariant center-distance scalar cannot distinguish conjugated axes:
# quaternion real part is invariant, nearest center distance squared=2-2|real|.
for q in (qi,qj,v(0,0,0,1)):
    assert S.simplify(2-2*S.Abs(((q0+q)/rt)[0]))==2-rt
print('PASS exact fully frustrated periodic trial orientation 48 equality rotations, center spin exhaustive 65536, rational SOS 100, center incidence budgets 1000, conjugate scalar 3')
# Exact completing-square and normalized energy deficit reserve.
for _ in range(1000):
    t=F(rng.randrange(0,100),7); a=F(rng.randrange(0,100),9)
    W=t*t
    assert W-a*t>=W/2-a*a/2
    p=F(rng.randrange(1,10),20); A=F(rng.randrange(0,10),3); N=rng.randrange(1,100)
    D=F(rng.randrange(0,100),5); T=F(rng.randrange(0,100),7)
    trial=F(rng.randrange(0,100),3)
    H=trial+W/2+p*D/2+p*T-A*A*p*p*N/2
    if H<=trial+p*p*N:
        assert W+p*D+2*p*T<=(A*A+2)*p*p*N
print('PASS 1000 exact rational square payment and curvature deficit controls')
