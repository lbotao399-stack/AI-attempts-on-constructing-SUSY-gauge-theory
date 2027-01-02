from fractions import Fraction as F
from itertools import combinations
from math import factorial

# Relative vacuum: arbitrary actual particle/hole orientation is absorbed
# in the physical CAR basis; all basis excitations mutually anticommute.
def add(a,b):
    out=dict(a)
    for k,v in b.items(): out[k]=out.get(k,F(0))+v
    return {k:v for k,v in out.items() if v}
def scale(a,k): return {m:x*k for m,x in a.items() if x*k}
def letter(a,i,create):
    out={}
    for m,v in a.items():
        bit=1<<i
        if bool(m&bit)==create: continue
        out[m^bit]=v*(-1)**((m&(bit-1)).bit_count())
    return out
def word(a,w):
    for i,c in reversed(w): a=letter(a,i,c)
    return a
def operator(a,terms):
    out={}
    for k,w in terms: out=add(out,scale(word(a,w),k))
    return out
def wedge(a,b):
    out={}
    for m,x in a.items():
        for n,y in b.items():
            if m&n: continue
            inv=sum((n&((1<<i)-1)).bit_count() for i in range(6) if m>>i&1)
            out=add(out,{m|n:x*y*(-1)**inv})
    return out
def r(a,rho): return sum(abs(v)*rho**m.bit_count() for m,v in a.items())
one={0:F(1)}
for p,q in combinations(range(6),2):
    D=[(F(1),()),(F(2,3),((p,True),(q,True)))]
    DP=operator(one,D)
    for i,j in combinations(range(6),2):
        K=[(F(1),()),(F(3,5),((i,False),(j,False)))]
        Q=[(F(1),()),(F(5,7),((i,True),(j,True)))]
        joint=operator(operator(one,Q),K)
        full=operator(joint,D)
        assert full==wedge(DP,joint)
        naive=wedge(operator(one,K),operator(one,Q))
        assert naive!=joint
        for rho,h in [(F(1,2),F(1)),(F(3,2),F(2)),(F(2),F(2))]:
            assert r(full,rho)<=r(DP,h)*r(joint,h)
# Divisor: three separately numbered, mutually disjoint regular pair terms.
d={3:F(2),12:F(3),48:F(5)}
term=one; e=one
for n in range(1,4):
    term=wedge(term,d)
    e=add(e,scale(term,F(1,factorial(n))))
direct=one
for i,a in d.items(): direct=wedge(direct,{0:F(1),i:a})
assert e==direct
assert e[63]==30
print("PASS: 225 ordered CAR cases; 675 radius caps; exact three-copy factorial")
