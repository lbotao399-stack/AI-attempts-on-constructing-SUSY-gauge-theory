#!/usr/bin/env python3
"""Exact finite quaternion diagnostic of aligned-frame endpoint identities."""
from fractions import Fraction as F
from random import Random
from itertools import product
rng = Random(20270102)
I = (F(1), F(0), F(0), F(0))
def mul(q,r):
    a,b,c,d=q;e,f,g,h=r
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def inv(q): return (q[0], -q[1], -q[2], -q[3])
def tr(q): return 2*q[0]
def randq():
    # rational parametrization of unit S^3, not restricted to commuting rotations
    t = [F(rng.randrange(-3,4), 4) for _ in range(3)]
    den = 1+sum(x*x for x in t)
    return ((2-den)/den, *(2*x/den for x in t))
def transport(g,path):
    q=I
    for x,y in zip(path,path[1:]):
        q=mul(q,g[x,y] if (x,y) in g else inv(g[y,x]))
    return q
def action(g,r):
    return {(x,y):mul(mul(r[x],u),inv(r[y])) for (x,y),u in g.items()}
def treepath(x):
    a,b=x
    path=[(0,0)]
    path += [(i,0) for i in range(1,a+1)]
    path += [(a,j) for j in range(1,b+1)]
    return path
sites=list(product(range(3),repeat=2))
edges=[(x,y) for x in sites for y in [(x[0]+1,x[1]),(x[0],x[1]+1)] if y in sites]
trials=32
checks=0
for _ in range(trials):
    raw = {e:randq() for e in edges}
    rep = raw.copy()
    changed = set(rng.sample(edges, rng.randrange(1,4)))
    for e in changed: rep[e]=randq()
    aux = {e:randq() for e in edges}
    rawg={x:transport(raw,treepath(x)) for x in sites}
    repg={x:transport(rep,treepath(x)) for x in sites}
    r={x:mul(inv(rawg[x]),repg[x]) for x in sites}
    aligned=action(aux,r)
    assert r[(0,0)]==I
    assert action(aligned,rawg)==action(aux,repg)
    for x in sites:
        p=treepath(x)
        if not any(e in changed for e in zip(p,p[1:])):
            assert r[x]==I
    for k in range(24):
        path=[rng.choice(sites)]
        for j in range(1+rng.randrange(9)):
            x=path[-1]
            path.append(rng.choice([y for y in sites if (x,y) in edges or (y,x) in edges]))
        assert transport(aligned,path)==mul(mul(r[path[0]],transport(aux,path)),inv(r[path[-1]]))
        checks+=1
        if path[0]==path[-1]:
            assert tr(transport(aligned,path))==tr(transport(aux,path))
    # Negative control: freeze repair but vary an intact raw tree edge, so the
    # isolated numerical equality r=1 is not an identity on an open good branch.
    x=(1,0);e=((0,0),x);u=raw[e]
    change=(F(3,5),F(4,5),F(0),F(0))
    assert mul(inv(mul(change,u)),u)!=I
print(f"PASS: {trials} exact frame alignment/root-locality trials; {checks} signed/repeated path checks; pointwise-identity negative control")
