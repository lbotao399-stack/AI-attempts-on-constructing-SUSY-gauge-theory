from fractions import Fraction as F
from itertools import product,combinations
from random import Random
import sympy as S
rng=Random(208)
rt=S.sqrt(2)
I=(F(1),F(0),F(0),F(0))
def qconj(q): return (q[0],-q[1],-q[2],-q[3])
def qmul(a,b):
    r,x,y,z=a; s,u,v,w=b
    return (r*s-x*u-y*v-z*w,r*u+s*x+y*w-z*v,r*v+s*y+z*u-x*w,r*w+s*z+x*v-y*u)
def qneg(q): return tuple(-x for x in q)
def dif2(a,b): return sum((x-y)**2 for x,y in zip(a,b))
def unit():
    v=[F(rng.randrange(-7,8),rng.randrange(1,9)) for _ in range(3)]
    A=sum(x*x for x in v)
    return ((1-A)/(1+A),*(2*x/(1+A) for x in v))
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def ensure_le(a,b):
    z=S.simplify(S.sympify(b)-S.sympify(a))
    assert z.is_nonnegative, z
# Arbitrary rational comparator spins in absorbed sign convention; all
# oriented signed links compared with independent actual quaternion perturbations.
for _ in range(100):
    v0,v1,v2,v3=[unit() for _ in range(4)]
    real_score=dot(v1,tuple(x+y for x,y in zip(v0,v2)))+dot(v3,tuple(x-y for x,y in zip(v2,v0)))
    d=2*rt-real_score
    R2=2*rt*d
    comp=[qmul(v0,qconj(v1)),qmul(v1,qconj(v2)),qmul(v2,qconj(v3)),qneg(qmul(v3,qconj(v0)))]
    actual=[unit() for _ in range(4)]
    E2=max(dif2(a,b) for a,b in zip(comp,actual))
    # Cyclic oriented sign correction is common on this face.
    phi=[tuple(rt*x for x in q[1:]) for q in actual]
    Q=sum((q[0]-1/rt)**2 for q in actual)+sum(dif2(phi[a],phi[b]) for a,b in combinations(range(4),2))+sum((dot(v,v)-1)**2 for v in phi)
    ensure_le(Q,1272*R2+232*E2)
    # Exact adjoint axial-vector identity: anti-symmetric part=2r[v]_cross.
    for q,ph in zip(actual,phi):
        r,x,y,z=q
        l=(2*r*x,2*r*y,2*r*z)
        e2=dif2(l,ph)
        ensure_le(e2,4*(r-1/rt)**2)
# Exact 2R row path average on a periodic layer, arbitrary rational vectors.
for n in range(5,14):
    for R in range(1,(n-1)//2+1):
        b={(x,y):tuple(F(rng.randrange(-3,4),5) for _ in range(3)) for x,y in product(range(n),repeat=2)}
        c={(x,y):tuple(F(rng.randrange(-3,4),5) for _ in range(3)) for x,y in product(range(n),repeat=2)}
        Q=F(0)
        for x,y in product(range(n),repeat=2):
            v=[b[x,y],c[(x+1)%n,y],b[x,(y+1)%n],c[x,y]]
            Q+=sum(dif2(v[i],v[j]) for i,j in combinations(range(4),2))
        D=sum(dif2(b[x,y],b[(x+R)%n,y]) for x,y in product(range(n),repeat=2))
        assert D<=4*R*R*Q
# Exact original m^-3 spin path coefficient. Spin projector P1^2=P1.
SX=S.Matrix([[0,1],[1,0]]); SY=S.Matrix([[0,-S.I],[S.I,0]])
gamma1=-S.kronecker_product(SY,SX); P1=(S.eye(4)-gamma1)/2
assert P1*P1==P1
for L in (3,5,7,9):
    h=(L-1)//2
    # x lies at embedded root, only K-intermediate on +direction1 face crosses in next step.
    C=S.zeros(4)
    for transverse in product(range(-h,h+1),repeat=3):
        u=(transverse[0],h,transverse[1],transverse[2])
        T=S.eye(4)*S.Rational(1,L**4)
        if u==(0,1,0,0): T-=P1
        C+=T*(-P1)*S.Rational(1,L**2)
    assert S.simplify(C-S.Rational(1,L**2)*(int(L==3)-S.Rational(1,L))*P1)==S.zeros(4)
    assert C[0,0]!=0
# Exact Grassmann 4-generator pair/covariance and axial coefficient algebra.
def expectation(vals): return sum(vals,F(0))/len(vals)
def cov(a,b): return expectation([x*y for x,y in zip(a,b)])-expectation(a)*expectation(b)
for _ in range(100):
    data=[[[F(rng.randrange(-10,11),7) for _ in range(3)] for _ in range(3)] for _ in range(6)]
    data2=[[[F(rng.randrange(-10,11),9) for _ in range(3)] for _ in range(3)] for _ in range(6)]
    def ax(R): return ((R[2][1]-R[1][2])/2,(R[0][2]-R[2][0])/2,(R[1][0]-R[0][1])/2)
    psi1=list(map(ax,data)); psi2=list(map(ax,data2))
    contracted=sum(cov([x[i] for x in psi1],[x[i] for x in psi2]) for i in range(3))
    comb=F(0)
    for j,k in ((1,2),(2,0),(0,1)):
        for (r,s,e),(u,v,f) in product(((k,j,1),(j,k,-1)),repeat=2):
            comb+=F(e*f,4)*cov([A[r][s] for A in data],[B[u][v] for B in data2])
    assert contracted==comb
    a,b,c,d,e,f=([F(rng.randrange(-10,11),5) for _ in range(6)] for _ in range(6))
    exp4=expectation([x*y-z*w+t*u for x,y,z,w,t,u in zip(a,b,c,d,e,f)])
    mean4=expectation(a)*expectation(b)-expectation(c)*expectation(d)+expectation(e)*expectation(f)
    assert exp4-mean4==cov(a,b)-cov(c,d)+cov(e,f)
print('PASS 100 exact rational local quaternion stiffness and 400 axial errors, 34 periodic row-path controls, 4 exact original spin m^-3 path controls, 100 signed axial/Grassmann covariance algebra')
