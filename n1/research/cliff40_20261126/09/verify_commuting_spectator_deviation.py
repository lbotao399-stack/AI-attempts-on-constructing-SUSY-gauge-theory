"""Exact finite Taylor controls, not a physical compact-law simulation."""
from fractions import Fraction as F
from itertools import product
from math import factorial

# keys (deviation order, commuting degree, real Gaussian degree)
def add(*ps):
    out={}
    for p in ps:
        for k,v in p.items(): out[k]=out.get(k,F(0))+v
    return {k:v for k,v in out.items() if v}
def scale(p,a): return {k:a*v for k,v in p.items() if a*v}
one={(0,0,0):F(1)}
def mul(p,q):
    out={}
    for (i,j,k),v in p.items():
        for (l,m,n),w in q.items():
            if i+l<=2 and j+m<=5:
                key=(i+l,j+m,k+n)
                out[key]=out.get(key,F(0))+v*w
    return {k:v for k,v in out.items() if v}
def exp(p):
    term=one; out=one
    for n in range(1,9):
        term=mul(term,p)
        out=add(out,scale(term,F(1,factorial(n))))
    return out
def moment(k):
    if k%2: return 0
    return factorial(k)//(2**(k//2)*factorial(k//2))
def expect(p):
    out={}
    for (i,j,k),v in p.items():
        key=(i,j,0)
        out[key]=out.get(key,F(0))+v*moment(k)
    return {k:v for k,v in out.items() if v}
def body(p): return {k:v for k,v in p.items() if k[1]==0}
def inv(p):
    q=add(p,scale(one,-1))
    assert all(i>0 for i,j,k in q)
    return add(one,scale(q,-1),mul(q,q))
def log(p):
    q=add(p,scale(one,-1))
    assert all(i>0 for i,j,k in q)
    return add(q,scale(mul(q,q),F(-1,2)))
count=0
for a,b,c,d,e in product(range(-2,3),repeat=5):
    ref={(0,1,0):F(a)}
    spectator={(1,1,1):F(b),(2,1,2):F(c)}
    gauge={(1,0,3):F(d),(2,0,2):F(e)}
    mark={(0,0,2):F(1),(1,0,1):F(d),(2,0,0):F(e)}
    full=exp(add(ref,spectator,gauge))
    reduced=exp(add(spectator,gauge))
    # degree truncation is exact for every retained coefficient
    assert full==mul(exp(ref),reduced)
    p=expect(reduced); v=expect(mul(reduced,mark))
    orig=expect(full); origmark=expect(mul(full,mark))
    assert p==mul(exp(scale(ref,-1)),orig)
    assert v==mul(exp(scale(ref,-1)),origmark)
    norm=mul(p,inv(body(p)))
    l=log(norm)
    # scalar first and second connected moments, same original body
    assert l=={k:x for k,x in { (2,1,0):F(c+3*b*d),(2,2,0):F(b*b,2)}.items() if x}
    marked=mul(v,inv(p))
    assert mul(marked,orig)==origmark
    assert all(j<=2 for (i,j,k) in marked)
    count+=1
print(f"PASS {count} exact commuting/marked coefficient cases, through t² and J⁵")
