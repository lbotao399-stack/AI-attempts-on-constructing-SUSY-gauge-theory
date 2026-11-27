from fractions import Fraction as F
from itertools import product
lam=(2,3,1); Z=sum(x**36 for x in lam)
E=({(0,1):F(2),(1,0):F(-1)},{(1,2):F(3),(2,1):F(1)})
M=({(0,1):F(3),(1,0):F(1)},{(1,2):F(-2),(2,1):F(2)})
fs={'E':E,'M':M}
r0=((11,21),(9,23)); r1=tuple((l,k) for k,l in r0)
def add(x,y,d=1):
    return tuple({q:a.get(q,0)+d*b.get(q,0) for q in set(a)|set(b)} for a,b in zip(x,y))
def coef(x,y,D,rails,wrong=False):
    acc=F(0)
    for m,d in enumerate(D):
        for (r,s),v in x[m].items():
            w=y[m].get((s,r) if wrong else (r,s),0)
            acc+=sum(lam[s]**k*lam[r]**l for k,l in rails)*v*w*d
    return acc/(2*Z)
for rails in (r0,r1):
    for D in ((1,0),(0,1),(1,1),(1,-1)):
        Q=lambda x:coef(x,x,D,rails)
        g=coef(E,M,D,rails)
        assert g==coef(M,E,D,rails)
        assert 2*g==Q(add(E,M))-Q(E)-Q(M)
        assert 4*g==Q(add(E,M))-Q(add(E,M,-1))
    for x,y in product(fs.values(),repeat=2):
        full=coef(x,y,(1,1),rails); spin=coef(x,y,(1,-1),rails)
        assert ((full+spin)/2,(full-spin)/2)==(coef(x,y,(1,0),rails),coef(x,y,(0,1),rails))
full=add(E,M)
assert coef(full,full,(1,1),r0)!=coef(full,full,(1,1),r1)
assert coef(E,E,(1,1),r0,wrong=True)!=coef(E,E,(1,1),r0)
print("PASS shared same Z, six coefficients, spin/flavour twists, electric adjoint and reversed probe checks")
