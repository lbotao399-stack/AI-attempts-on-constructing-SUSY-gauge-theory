"""Deterministic positive label-grammar check; not a Lean/native certificate."""
from fractions import Fraction as F
from random import Random
r=Random(20270102)
def product(a,b): return {(p,q):v*w for p,v in a.items() for q,w in b.items()}
def add(a,b):return {(0,p):v for p,v in a.items()}|{(1,p):v for p,v in b.items()}
def scale(a,c):return {p:abs(c)*v for p,v in a.items()}
def power(a,n):
    out={():F(1)}
    for _ in range(n): out=product(out,a)
    return out
def series(a):return {(n,p):v for n in range(3) for p,v in power(a,n).items()}
one={():F(1)}
def build(l):
    S,A,E,P0,P1,H,G,Ep,Eh,fe,fh=l
    B=add(one,product(product(add(one,scale(P0,-1)),G),P0))
    Z=product(A,series(E))
    AF=add(one,scale(S,F(3,7)))
    AG=add(scale(S,F(3,7)),one)
    KT=add(product(product(P0,product(AF,B)),Z),product(product(add(one,scale(H,-1)),AG),Z))
    M0=product(product(B,KT),AF)
    return [one,scale(one,F(2,3)),one,P1,add(one,scale(P1,-1)),M0,add(one,scale(M0,-1)),add(fe,Ep),add(fh,Eh)]
def pull(p,inv):
    if isinstance(p,str): return inv[p]
    if isinstance(p,tuple): return tuple(pull(x,inv) for x in p)
    return p
for _ in range(50):
    leaves=[]; mapped=[]; inv={}
    for i in range(11):
        a=f'p{i}'; b=f'q{i}'
        val=F(r.randrange(1,20),r.randrange(1,20)); leaves.append({a:val}); mapped.append({b:val});inv[b]=a
    for p,q in zip(build(leaves),build(mapped)):
        assert p=={pull(k,inv):v for k,v in q.items()}
print('PASS 50 exact seven/singleton-label and P/G composed nine-price replays')
