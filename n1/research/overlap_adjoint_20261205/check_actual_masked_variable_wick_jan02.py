from fractions import Fraction as F
from random import Random
rng=Random(20270102)
def mul(a,b): return [[sum(a[i][k]*b[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
def add(a,b): return [[a[i][j]+b[i][j] for j in range(2)] for i in range(2)]
def scale(a,c): return [[c*x for x in row] for row in a]
I=[[F(1),F(0)],[F(0),F(1)]]
P0=[[F(1),F(0)],[F(0),F(0)]]
P1=[[F(0),F(0)],[F(0),F(1)]]
for _ in range(64):
    g=[[F(rng.randint(1,9),rng.randint(1,9)) for _ in range(2)] for _ in range(2)]
    B=add(I,mul(g,P0))
    assert B!=add(I,mul(g,P1))
    assert add(P1,add(I,scale(P1,-1)))==I
    raw,flat,free=[[[F(rng.randrange(-9,10),rng.randrange(1,10)) for _ in range(2)] for _ in range(2)] for _ in range(3)]
    ep=add(free,add(raw,scale(flat,-1)))
    assert add(add(ep,flat),scale(free,-1))==raw
print("64 exact distinct-P1 and sharp-end algebra diagnostics PASS")
a=[[F(1),F(2)],[F(0),F(1)]]
b=[[F(1),F(0)],[F(3),F(1)]]
assert mul(a,b)!=mul(b,a)
print("noncommuting chronological ordering diagnostic PASS")
