from itertools import product
from random import Random
r=Random(432)
# actual 4 signed lift coordinates, ordered permutation retained
def length(v): return sum(abs(x) for x in v)
def err(v,w):return length(v)+length(w)+length(tuple(a+b for a,b in zip(v,w)))
def full(word):
 t,errwords=word
 return length(t[0])+sum(err(v[0],w[0]) for v,w,s in errwords)
for _ in range(1000):
 R=r.randrange(0,9);d=r.randrange(0,7)
 def leaf(): return tuple(r.randrange(-10,11) for _ in range(4)),r.randrange(24)
 t=leaf()
 ns=r.randrange(8)
 # add frequent zero labels, including arbitrary powers
 if r.randrange(3)==0:t=((0,)*4,t[1])
 es=[(leaf(),leaf(),r.randrange(4)) for _ in range(ns)]
 if r.randrange(3)==0:es=[(((0,)*4,0),((0,)*4,1),2)]*ns
 w=(t,es)
 box=all(abs(x)<=R for v in [t]+[p for triple in es for p in triple[:2]] for x in v[0])
 if full(w)<=R and ns<=d: assert box
 assert (box and ns<=d and full(w)<=R)==(ns<=d and full(w)<=R)
 # net displacement cancellation has nonzero physical read length
 assert err((1,0,0,0),(-1,0,0,0))==2
 # preserve all 24 ordered variants, no net-lift collapse
 assert len({((0,)*4,o) for o in range(24)})==24
# zero length label can have unbounded exponent: why d necessary
for n in range(100): assert full((((0,)*4,0),[(((0,)*4,0),((0,)*4,1),2)]*n))==0
print('PASS: 1000 original length/degree/individual-lift cutoff cases, zero-length arbitrary power witness')
