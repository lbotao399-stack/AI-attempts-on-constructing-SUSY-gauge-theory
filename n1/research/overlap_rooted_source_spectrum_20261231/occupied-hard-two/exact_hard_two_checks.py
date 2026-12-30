"""Exact finite regression of actual link geometry and noncommutative
Haar shear inverse, including N=1. Q8 is a finite SU(2) subgroup; this
does not test the full continuous Haar law, which is proved in Lean."""
from itertools import product

counts=0
for n in range(1,9):
    sites=product(range(n),repeat=4)
    F,S=set(),set()
    for x in sites:
        y=tuple(2*t+1 for t in x)
        for j in range(4):
            f=(y,j)
            z=list(y);z[j]=(z[j]+1)%(2*n)
            s=(tuple(z),j)
            assert f not in F and s not in S
            F.add(f);S.add(s)
            counts+=1
    assert not F&S
    assert len(F)==len(S)==4*n**4
    assert 4*(2*n)**4-len(S)==60*n**4
    assert 4*(2*n)**4-len(S|F)==56*n**4
print("actual coarse link pairs checked, N=1..8:",counts)

# Signed quaternion basis Q8. Product table entries (sign,index):
table=[
 [(1,0),(1,1),(1,2),(1,3)],
 [(1,1),(-1,0),(1,3),(-1,2)],
 [(1,2),(-1,3),(-1,0),(1,1)],
 [(1,3),(1,2),(-1,1),(-1,0)],
]
Q=[(s,i) for s in(-1,1) for i in range(4)]
def mul(x,y):
    s,i=x;t,j=y;u,k=table[i][j]
    return (s*t*u,k)
def inv(x): return x if x[1]==0 else (-x[0],x[1])
out=set();wrong=0
for R,T in product(Q,repeat=2):
    V=mul(R,T)
    out.add((R,V))
    assert mul(inv(R),V)==T
    wrong+=int(mul(V,inv(R))!=T)
assert len(out)==64 and wrong>0
print("exact noncommutative inverse pairs:",len(out))
print("wrong right-inverse order rejected on",wrong,"of 64 pairs")
# Independent held fibers with two disjoint pairs are still one global bijection.
out2=set()
for r,s,t,u in product(Q,repeat=4):
    v,w=mul(r,s),mul(t,u)
    out2.add((r,t,v,w))
    assert mul(inv(r),v)==s and mul(inv(t),w)==u
assert len(out2)==4096
print("joint two-pair bijections:",len(out2))
print("PASS (not an interacting-weight factorization test)")
