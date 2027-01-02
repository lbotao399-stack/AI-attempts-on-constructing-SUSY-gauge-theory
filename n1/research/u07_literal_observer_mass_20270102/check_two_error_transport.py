"""Exact ordered rational SU(2) coarse/fine path comparison and phase.
A synthetic bounded-error raw field; not the fitted physical source.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations
import random
rng=random.Random(20270102)

one=(F(1),F(0),F(0),F(0))
L=3
depth=2
n0=2
R=L**depth
n=lambda s:n0*L**s
m=5
orders=list(permutations(range(4)))

def mul(u,v):
    a,b,c,d=u;e,f,g,h=v
    return a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e

def inv(q):
    return q[0],-q[1],-q[2],-q[3]

def r2(q):
    assert sum(x*x for x in q)==1
    return 2*(1-q[0])

def adjdiff2(u,v):
    q=mul(u,inv(v));assert sum(x*x for x in q)==1
    return 4*(1-q[0]**2)

def small(a,t):
    # Rational half-angle circle; fundamental chord exactly 2|s|.
    c=(1-t*t)/(1+t*t);s=2*t/(1+t*t)
    q=[F(0)]*4;q[0]=c*c-s*s;q[a+1]=2*c*s
    return tuple(q),2*abs(s)

fine_q=[];coarse_q=[]
for a in range(3):
    for sign in (-1,1):
        fine_q.append(small(a,F(sign,100))[0])
        coarse_q.append(small(a,F(sign,50))[0])
fine_q.append(one);coarse_q.append(one)
fine_r=small(0,F(1,100))[1]
Delta=small(0,F(1,50))[1]
delta0=4*fine_r

def hash_pick(x,a,stage,size):
    return (sum((k+5)*(v+7)**2 for k,v in enumerate(x))+17*a+31*stage)%size

@lru_cache(None)
def poslink(stage,x,a):
    assert all(0<=i<n(stage) for i in x)
    if stage==depth:
        return fine_q[hash_pick(x,a,stage,len(fine_q))]
    y=tuple(L*i for i in x)
    u,_,_=walk(stage+1,y,[(a,1)]*L)
    q=coarse_q[hash_pick(x,a,stage,len(coarse_q))]
    v=mul(q,u)
    assert r2(mul(v,inv(u)))<=Delta**2
    return v

def step(x,a,e):
    y=list(x);y[a]+=e;return tuple(y)

def walk(stage,x,seq):
    u=one;phase=1
    for a,e in seq:
        y=step(x,a,e)
        pos=x if e>0 else y
        pos=tuple(v%n(stage) for v in pos)
        link=poslink(stage,pos,a)
        if e<0:
            link=inv(link)
        u=mul(u,link)
        # literal positive predecessor seam on either signed step
        if pos[a]==n(stage)-1:
            phase=-phase
        assert (1 if (y[a]//n(stage)-x[a]//n(stage))%2==0 else -1) == (-1 if pos[a]==n(stage)-1 else 1)
        x=y
    return u,phase,x

def ordered(dx,o):
    seq=[]
    for a in o:
        d=dx[a];seq += [(a,1 if d>0 else -1)]*abs(d)
    return seq

def scaled(x,k):
    return tuple(k*i for i in x)

seam_cases=0
for trial in range(200):
    root=tuple(rng.randrange(-1,n0+1) for _ in range(4))
    dx1=[sum(rng.randrange(-1,2) for _ in range(m)) for _ in range(4)]
    dx2=[sum(rng.randrange(-1,2) for _ in range(m)) for _ in range(4)]
    seq1=ordered(dx1,rng.choice(orders));seq2=ordered(dx2,rng.choice(orders))
    u1,p1,z1=walk(1,scaled(root,L),seq1)
    u2,p2,z=walk(2,scaled(z1,L),seq2)
    original=mul(u1,u2);p_orig=p1*p2
    finer=[e for e in seq1 for _ in range(L)]+seq2
    u,p,zz=walk(2,scaled(root,R),finer)
    assert zz==z and p==p_orig
    seam_cases+=int(p==-1)
    assert len(finer)<=2*m*(R-1)
    assert adjdiff2(original,u)<=(2*Delta*len(seq1))**2
    assert 2*len(seq1)<=F(4*m*(R-1),L-1)
    # A true centered child of the original root.
    x=tuple(R*k+rng.randrange(-(R-1)//2,(R-1)//2+1) for k in root)
    rootfine=scaled(root,R)
    child_dx=[a-b for a,b in zip(x,rootfine)]
    child=ordered(child_dx,range(4))
    child_u,child_p,child_out=walk(2,rootfine,child)
    assert child_out==x and len(child)<=2*(R-1)
    W=mul(inv(child_u),original)
    Wphase=child_p*p_orig
    concat=[(a,-e) for a,e in reversed(child)]+finer
    c,cp,cz=walk(2,x,concat)
    assert cp==Wphase and cz==z
    assert adjdiff2(W,c)<=(2*Delta*len(seq1))**2
    direct=ordered([a-b for a,b in zip(z,x)],range(4))
    T,Tp,Tz=walk(2,x,direct)
    assert Tz==z and Tp==Wphase
    d=len(concat)
    assert d<=2*(m+1)*(R-1)
    assert adjdiff2(c,T)<=(delta0*d*(d-1))**2
    E=F(4*m*(R-1),L-1)*Delta+4*(m+1)**2*(R-1)**2*delta0
    assert adjdiff2(W,T)<=E**2

# Exact exponent arithmetic on original gamma=chi/32 for several chi.
for i in range(1,65):
    chi=F(i,4096)
    gamma=chi/32
    assert 2*gamma-chi==-15*chi/16
    assert 2*gamma-F(3,2)*chi==-23*chi/16
    assert 4*gamma-2*chi==-15*chi/8
print('PASS 200 two-stage actual ordered-lift comparisons;',
      seam_cases,'nontrivial AP composite phases; 64 exact exponents.')
