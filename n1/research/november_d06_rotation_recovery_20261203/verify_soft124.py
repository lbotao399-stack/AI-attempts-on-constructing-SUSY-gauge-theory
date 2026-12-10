"""Exact finite replays only. No numerical Wilson estimate from these fixtures."""
from fractions import Fraction as Q
from itertools import product
from random import Random

rng=Random(44306)
def pairs(n):
    return [(a,b) for a in range(n) for b in range(n)]
cases=0
for n in (2,3,4):
    grid=pairs(n)
    for pattern in range(1<<(n*n)):
        w=lambda a,b: pattern>>(a*n+b)&1
        changes=sum((w(a,b)!=w((a+1)%n,b))+(w(a,b)!=w(a,(b+1)%n)) for a,b in grid)
        neg=pattern.bit_count()
        assert 2*neg*(n*n-neg) <= n**3*changes
        if n*n <= 4*neg <= 3*n*n: assert 8*changes>=3*n
        cases+=1
print("all transverse signs N=2,3,4; canonical-path bound:",cases)
# The torus cocycle; strip boundaries and boundary windings are tested directly.
strips=0
for n in (3,4,7):
    for trial in range(40):
        z=[[[[rng.randrange(2) for _ in range(n)] for _ in range(n)] for _ in range(n)] for _ in range(3)]
        def get(j,p): return z[j][p[0]%n][p[1]%n][p[2]%n]
        def step(p,j):
            q=list(p); q[j]=(q[j]+1)%n; return tuple(q)
        def face(p,j,k): return get(j,p)^get(k,step(p,j))^get(j,step(p,k))^get(k,p)
        for y,zp in pairs(n):
            for direction in (1,2):
                a=b=par=0
                for x in range(n):
                    p=(x,y,zp); a^=get(0,p); b^=get(0,step(p,direction)); par^=face(p,0,direction)
                assert a^b==par
                strips+=1
print("actual mod-2 Stokes with transverse edge signs:",strips)
# Noncommuting rational SU(2) near identity, test lifted boundary matrices and trace sign.
def mul(a,b):
    w,x,y,z=a; v,p,q,r=b
    return (w*v-x*p-y*q-z*r,w*p+v*x+y*r-z*q,w*q+v*y+z*p-x*r,w*r+v*z+x*q-y*p)
def conj(q): return (q[0],-q[1],-q[2],-q[3])
def u(axis,t):
    x=[Q(0)]*3;x[axis]=2*t/(1+t*t)
    return ((1-t*t)/(1+t*t),*x)
def hol(a,b,c,d): return mul(mul(a,b),mul(conj(c),conj(d)))
for j in range(320):
    edges=[u(rng.randrange(3),Q(rng.randrange(1,8),100)) for _ in range(4)]
    pert=[u(rng.randrange(3),Q(rng.randrange(1,7),2000)) for _ in range(4)]
    assert all(sum(x*x for x in (q[0]-1,*q[1:]))<Q(1,64)**2 for q in pert)
    signs=[rng.choice((-1,1)) for _ in range(4)]
    ep=[tuple(s*v for v in mul(a,q)) for a,q,s in zip(edges,pert,signs)]
    c=hol(*edges)[0]; d=hol(*ep)[0]
    sign=signs[0]*signs[1]*signs[2]*signs[3]
    assert abs(d-sign*c)<=Q(4,64)
    if sign<0: assert min(c,d)<=Q(1,16)
print("exact SU(2) lift alignment, forward/inverse faces: 320")
# Test the ungated conditional centered projection and gated norm mixture algebra.
for j in range(300):
    n=19
    a=[(rng.randrange(3),rng.randrange(6),rng.randrange(2),Q(rng.randrange(-17,18)),Q(rng.randrange(1,12))) for _ in range(n)]
    if not any(x[2] for x in a): continue
    Z=sum(x[-1] for x in a)
    def proj(a,spec):
        totals={}
        for o,t,g,f,p in a:
            k=spec(o,t)
            if k not in totals: totals[k]=[0,0]
            totals[k][0]+=p*f; totals[k][1]+=p
        return {k:x/y for k,(x,y) in totals.items()}
    p0=proj(a,lambda o,t:o); p1=proj(a,lambda o,t:(o,t))
    norm=sum(p*(p1[o,t]-p0[o])**2 for o,t,g,f,p in a)/Z
    pairing=sum(p*f*(p1[o,t]-p0[o]) for o,t,g,f,p in a)/Z
    assert norm==pairing
    for o,t in p1:
        rows=[x for x in a if (x[0],x[1])==(o,t)]; weights=[sum(x[4] for x in rows if x[2]==g) for g in (0,1)]
        av=[sum(x[4]*x[3] for x in rows if x[2]==g)/weights[g] if weights[g] else 0 for g in (0,1)]
        p=weights[1]/sum(weights); pos,neg=av[1],av[0]
        assert p1[o,t]**2-p*pos**2==(1-p)*neg**2-p*(1-p)*(pos-neg)**2
print("finite normalized source projection/conditional gate blends: 300")
assert 4*Q(109845,64000)-4>2 and (4*Q(109845,64000)-4)*Q(3,4)>2
assert 4*Q(15,16)-2==Q(7,4)
print("Wilson physical and bulk exponents exact")
