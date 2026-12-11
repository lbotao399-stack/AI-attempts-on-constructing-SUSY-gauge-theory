#!/usr/bin/env python3
"""Exact geometric / finite-algebra checks for R136's actual orbit-channel bound.

Not a simulation of the Wilson measure, and not formalization of continuous
relative entropy or its native prior moments. Nonabelian path quotients are
checked in exact rational unit quaternions. Gaussian statistics are the exact
rational part of their analytic KL formula.
"""
from pathlib import Path
from fractions import Fraction as Q
from random import Random
from hashlib import sha1
from itertools import product
from math import ceil

here=Path(__file__).resolve().parent
scope="n1/research/november_d06_rotation_recovery_20261203"
pins={
 "center_quotient_covariant_transport.md": "cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9",
 "collective134.md": "97ad7d945335f44be0571344c4142ff9559f9e96",
 "clip_entropy134.md": "910b34a068585baa255d1135b4571d86ac7204f4",
 "compressed_gibbs_heatbath.md": "69cec95f49d52927e6a12e564e7cd27e2de68d43",
 "observation134.md": "85075931978ed840c8ded1a6905d6971b9dc17e0",
 "orbit_middle135.md": "b2e3a222845b2395fc0fb33ac53245cdecd5db94",
 "capped_source_trace135.md": "754a39db6bee776b6476764634c341c3329efa33",
 "actual_scalar_source_entropy.md": "ef917c7b875f30f4472b435d31505faea48424c1",
 "sparse_terminal135.md": "9839b6a8d1469d64927c4678125933349a8eb0ac",
}
for name, pin in pins.items():
    paths=(here/name,here.parent/"r135_leads/replay_repo"/scope/name)
    b=next(p for p in paths if p.is_file()).read_bytes()
    assert sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()==pin, name

rng=Random(1362026)
cut_shifts=0
sparse_shift_cases=0
for N in range(5,34):
    for L in range(1,N+1):
        k=(N+L-1)//L
        d,r=divmod(N,k)
        lens=[d+1]*r+[d]*(k-r)
        assert len(lens)==k and max(lens)<=L and min(lens)>=1
        assert sum(lens)==N and max(lens)-min(lens)<=1
        cuts=set()
        boundary=0
        for length in lens:
            cuts.add((boundary+length-1)%N)
            boundary+=length
        assert len(cuts)==k
        for e in range(N):
            count=sum((e-u)%N in cuts for u in range(N))
            assert count==k
            assert Q(count,N)<=Q(2,L)
            cut_shifts+=1
        # Each axis independently chooses its shift by the exact mean bound;
        # any deterministic sparse set can weight different oriented cuts.
        S=set((tuple(rng.randrange(N) for _ in range(4)),rng.randrange(4))
              for _ in range(180))
        count=0
        for j in range(4):
            edges=[x[j] for x,axis in S if axis==j]
            cnts=[sum((a-u)%N in cuts for a in edges) for u in range(N)]
            assert sum(cnts)==k*len(edges)
            count+=min(cnts)
        assert count<=Q(2,L)*len(S)
        sparse_shift_cases+=1

ID=(Q(1),Q(0),Q(0),Q(0))
def qmul(a,b):
    w,x,y,z=a; W,X,Y,Z=b
    return (w*W-x*X-y*Y-z*Z,
            w*X+x*W+y*Z-z*Y,
            w*Y-x*Z+y*W+z*X,
            w*Z+x*Y-y*X+z*W)
def qinv(a):
    return (a[0],-a[1],-a[2],-a[3])
def qprod(seq):
    out=ID
    for a in seq:
        out=qmul(out,a)
    return out
def step(x,j):
    return tuple(v+(i==j) for i,v in enumerate(x))
# Rational parametrization of S^3 by stereographic coordinates. This permits
# arbitrary noncommuting unit quaternions, not only a finite group test.
def randq():
    v=[Q(rng.randrange(-4,5),rng.randrange(1,4)) for _ in range(3)]
    n=sum(a*a for a in v)
    q=((1-n)/(1+n), *(2*a/(1+n) for a in v))
    assert qmul(q,qinv(q))==ID
    return q
def path_eval(word,shape,links,start=(0,0,0,0)):
    x=start; u=ID
    for j in word:
        y=step(x,j)
        assert all(0<=a<b for a,b in zip(x,shape))
        assert all(0<=a<b for a,b in zip(y,shape))
        if (x,j) not in links:
            links[x,j]=randq()
        u=qmul(u,links[x,j])
        x=y
    return u,x
axial_swaps=0
axial_edges=0
for _ in range(320):
    shape=tuple(rng.randrange(2,7) for _ in range(4))
    L=max(shape)
    j=rng.randrange(4)
    x=tuple(rng.randrange(n-(i==j)) for i,n in enumerate(shape))
    y=step(x,j)
    rootword=[a for a in range(4) for _ in range(x[a])]
    sorted_y=[a for a in range(4) for _ in range(y[a])]
    old=rootword+[j]
    links={}
    initial,last=path_eval(old,shape,links)
    assert last==y
    nr_swaps=0; diffs=[]
    pos=len(old)-1
    while pos>0 and old[pos-1]>j:
        a=old[pos-1]
        p,z=path_eval(old[:pos-1],shape,links)
        ab,z1=path_eval([a,j],shape,links,z)
        ba,z2=path_eval([j,a],shape,links,z)
        assert z1==z2
        new=old[:pos-1]+[j,a]+old[pos+1:]
        A,_=path_eval(old,shape,links)
        B,_=path_eval(new,shape,links)
        direct=qmul(A,qinv(B))
        plaquette=qprod([p,ab,qinv(ba),qinv(p)])
        assert direct==plaquette
        diffs.append(direct)
        old=new; pos-=1; nr_swaps+=1
        axial_swaps+=1
    assert old==sorted_y
    final,last=path_eval(old,shape,links)
    assert last==y
    assert qprod(diffs)==qmul(initial,qinv(final))
    assert nr_swaps==sum(x[j+1:])<=3*(L-1)
    axial_edges+=1

# Exact finite trace and mean term of the standard Gaussian KL for arbitrary
# t>0 and unit quaternion direction, independent of the output conditioning.
gaussian=0
for n,d in product(range(1,45),range(1,12)):
    t=Q(n,d)
    sig=t+t*t/4
    u=randq()
    norm2=sum(a*a for a in u)
    assert norm2==1
    assert 4*(t/sig-1)+(t*t*norm2)/sig==0
    gaussian+=1

# Rounding of real balancing parameter; exact rational examples intentionally
# choose b/a as a perfect rational cube.
balance=0
for n,d in product(range(1,35),range(1,26)):
    x=Q(n,d)
    A=Q(rng.randrange(1,40),rng.randrange(1,40))
    B=A*x**3
    if x>=1:
        L=ceil(x)
        assert x<=L<=2*x
        assert A*L**2+B/L<=5*A*x**2
    else:
        assert B<=A*x**2
    balance+=1
print("source pins",len(pins),"cyclic cuts",cut_shifts,"arbitrary sparse shifts",sparse_shift_cases,
      "axial edges",axial_edges,"exact nonabelian plaquette swaps",axial_swaps,
      "Gaussian quadratic cancellations",gaussian,"rounded balances",balance)
