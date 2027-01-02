"""Deterministic physical inequality/rare-prefix diagnostics,
not a native actual selected lattice or full fitted history."""
from fractions import Fraction as F
import random, math
rng=random.Random(20270102)

def sm(x):return F(1) if x<=1 else F(0) if x>=4 else (4-x)/3
def profile(a,x):return sm((x/a)**2)
def product_f(v):
    p=F(1)
    for a in v:p*=a
    return p
for _ in range(1000):
    t=F(1,10**6); S=F(rng.randrange(1,40)); delta=F(1,4)
    W=F(5); cchart=F(8); K=F(12); guard=delta/(100*K)
    sf=set(range(7)); args=list(sf)
    muerr=guard*t/2
    z=[F(rng.randrange(0,301),100)*guard*S for i in args]
    rare=[profile(guard*S/2,u) for u in z]
    P=product_f(rare)
    if P:
        assert max(z)<=guard*S
        diff=muerr+t*max(z)/S
        fine=delta*t/4+4*diff
        noise=W*t/4+K*diff
        broad=cchart*t/2+diff
        assert fine<delta*t/2 and noise<W*t/2 and broad<cchart*t
        assert profile(delta*t,fine)==1 and profile(W*t,noise)==1 and profile(cchart*t,broad)==1
    # Literal telescope preserves a value zero on joint-profile support.
    h=F(0) if P else F(rng.randrange(-10,11),7)
    telesc=sum((1-rare[i])*product_f(rare[:i])*h for i in range(len(rare)))
    assert telesc==h

def mul(q,r):
    a,b,c,d=q; e,f,g,h=r
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def norm(q):return math.sqrt(sum(x*x for x in q))
def exp(a):
    u=norm(a)
    return (math.cos(u),*(math.sin(u)/u*x if u else 0 for x in a))
def diff(q,r):return norm([x-y for x,y in zip(q,r)])
for _ in range(1000):
    A=[tuple(rng.gauss(0,.1) for j in range(3)) for i in range(4)]
    D=[tuple(rng.gauss(0,1e-3) for j in range(3)) for i in range(4)]
    X=[exp(a) for a in A]; Y=[exp(tuple(x+y for x,y in zip(a,d))) for a,d in zip(A,D)]
    assert all(diff(x,y)<=norm(d)+1e-12 for x,y,d in zip(X,Y,D))
    p=q=(1.,0.,0.,0.)
    for x,y in zip(X,Y):p=mul(p,x);q=mul(q,y)
    assert diff(p,q)<=sum(norm(d) for d in D)+1e-12

# Exact rooted path-minus-connector annihilation of gradient on scalar
# lifted fields; the real Q_r identity is the original physical donor.
for _ in range(500):
    phi={(i,j):F(rng.randrange(-10,11),11) for i in range(5) for j in range(3)}
    path1=[(0,0),(1,0),(1,1),(2,1),(3,1),(4,1)]
    path2=[(0,0),(0,1),(1,1),(2,1),(2,2),(3,2),(4,2),(4,1)]
    grad=lambda p:sum(phi[y]-phi[x] for x,y in zip(p,p[1:]))
    w=F(rng.randrange(0,11),10)
    assert grad(path1)==w*grad(path1)+(1-w)*grad(path2)==phi[(4,1)]-phi[(0,0)]
print('PASS 1000 exact default plateau/rare telescope thresholds; 1000 SU2 group/plaquette perturbations; 500 exact rooted gradient annihilation')
