"""Finite checks for R151; no continuum inference or interacting simulation."""
from fractions import Fraction as F
from hashlib import sha1
from itertools import product
from math import prod
from pathlib import Path
from random import Random
import sys

source = Path(sys.argv[1])
pins = {
    'cut_renyi150.md': '28028b6a780928c797a6d12adde025325443cc59',
    'marked_boundary_cross150.md': '511f5cb87c7653d460154547170c112f4163b6b6',
    'marked_angular_flux150.md': '8c78149b5bbf8e5ce6f5f93d73200871c4cb854d',
    'clip_entropy134.md': '910b34a068585baa255d1135b4571d86ac7204f4',
    'collective134.md': '97ad7d945335f44be0571344c4142ff9559f9e96',
    'next150.md': 'e29ae55a1f3f5bba1d8476871e7725649decd1b9'}
for n,h in pins.items():
    b=(source/n).read_bytes()
    assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h
rng = Random(151)
# Q8 as actual unit fundamental quaternions ±1,±i,±j,±k.
Q=(1,-1,2,-2,3,-3,4,-4)
mul=[[1,2,3,4],[2,-1,4,-3],[3,-4,-1,2],[4,3,-2,-1]]
def m(x,y): return (1 if x*y>0 else -1)*mul[abs(x)-1][abs(y)-1]
def iv(x): return x if abs(x)==1 else -x
def word(*xs):
    a=1
    for x in xs: a=m(a,x)
    return a
def real(x): return x if abs(x)==1 else 0
def trans(a,l,r): return tuple(word(l,x,iv(r)) for x in a)
def w(a,b,l,r):
    return prod(2+real(word(x,r,y,iv(l))) for x,y in zip(a,b))
def kernel(a,b): return F(sum(w(a,b,l,r) for l,r in product(Q,repeat=2)),64)
for _ in range(256):
    a,b,c,d=[tuple(rng.choices(Q,k=2)) for _ in range(4)]
    i,j,k,l=rng.choices(Q,k=4)
    assert kernel(trans(a,i,j),trans(b,k,l))==kernel(a,b)
    assert kernel(a,b)*kernel(trans(a,i,j),d)==kernel(a,d)*kernel(trans(a,i,j),b)
    assert kernel(c,b)>0
# nonconstant post-Haar odds and a spurious pure-frame raw price.
a=(1,1); b=(1,-1); c=(1,1); d=(1,-1)
assert kernel(a,c)*kernel(b,d)!=kernel(a,d)*kernel(b,c)
a2=trans(a,-1,1); c2=trans(c,-1,1)
assert kernel(a,c)*kernel(a2,c2)==kernel(a,c2)*kernel(a2,c)
assert w(a,c,1,1)*w(a2,c2,1,1)!=w(a,c2,1,1)*w(a2,c,1,1)
# Chain summation, including zero and signed factors.
nchain=0
for k in range(1,11):
    for _ in range(12):
        ed=[(rng.randint(1,9),rng.randint(1,9)) for _ in range(k)]
        z,d=0,0
        for ss in product((1,-1),repeat=k):
            t=ss+(1,)
            wt=prod(p if t[i]==t[i+1] else q for i,(p,q) in enumerate(ed))
            z+=wt; d+=wt*t[0]
        assert F(d,z)==prod(F(p-q,p+q) for p,q in ed)
        nchain+=1
# True conditional normalized pressure gradient, with both partition functions.
# Finite interacting asymmetric fields + a positive nonlinear core weight.
nrep=0
for k in (1,2,3):
  for h in (F(-1,5),F(0),F(1,4)):
    states=(0,1,2)
    xscore=(-2,0,3)
    def core(x): return (1+h*xscore[x])**2
    def f(x): return 2*xscore[x]/(1+h*xscore[x])
    ks=[[[F(rng.randint(1,11),rng.randint(1,5)) for _ in states]
               for _ in states] for i in range(k)]
    paths=list(product(states,repeat=k))
    def pw(xs,y):
        t=xs+(y,)
        return core(xs[0])*prod((t[i]+1)*ks[i][t[i]][t[i+1]] for i in range(k))
    marg=[]
    for y in states:
        z=sum(pw(x,y) for x in paths)
        marg.append([(x+(y,),pw(x,y)/z) for x in paths])
    def score(y): return sum(f(x[0])*p for x,p in marg[y])
    def tf(x,b):
        r=F(1)
        for i,K in enumerate(ks):
            p=K[x[i]][x[i+1]]*K[b[i]][b[i+1]]
            q=K[x[i]][b[i+1]]*K[b[i]][x[i+1]]
            r*=F(p-q,p+q)
        return r
    for y,y2 in product(states,repeat=2):
        lhs=score(y)-score(y2)
        rhs=sum(px*pb*(f(x[0])-f(b[0]))*tf(x,b)
                for x,px in marg[y] for b,pb in marg[y2])
        assert lhs==rhs
        nrep+=1
# A simple exact guard for the high-attenuation physical term. Orientations matter.
nprice=0
for N in (8,16,32,64):
  for P in (1,2,4):
    a=F(P,N)
    for p in (8,12,16):
      for v in (6,7):
        assert a**(-v)*F(1,N**p)<=F(N**v,N**p)
        nprice+=1
print(f'{len(pins)} immutable input blobs; 256 finite nonabelian Q8 gauge-frame pairs + nontrivial/pure-frame fixtures; {nchain} exact serial sign chains; {nrep} exact asymmetric normalized nonlinear pressure gradient pairs; {nprice} physical price guards')
