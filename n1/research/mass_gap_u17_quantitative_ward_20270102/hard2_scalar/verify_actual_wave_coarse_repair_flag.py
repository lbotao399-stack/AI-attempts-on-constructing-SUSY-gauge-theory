"""Exact path telescope and true rectangular owner geometry diagnostics; repair law is proved separately."""
from fractions import Fraction as F
from itertools import product
from random import Random
R=Random(20270102)
I=((F(1),F(0)),(F(0),F(1)));A=((F(3,5),F(-4,5)),(F(4,5),F(3,5)));B=((F(1),F(0)),(F(0),F(-1)));Z=((F(0),F(0)),(F(0),F(0)))
def mul(a,b):return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(2)) for j in range(2)) for i in range(2))
def plus(a,b):return tuple(tuple(a[i][j]+b[i][j] for j in range(2)) for i in range(2))
def minus(a,b):return tuple(tuple(a[i][j]-b[i][j] for j in range(2)) for i in range(2))
def inv(a):return tuple(zip(*a))
def prod(xs):
 out=I
 for x in xs:out=mul(out,x)
 return out
checks=0;flags=0
for _ in range(300):
 n=R.randrange(1,20);v=[];u=[];true_bad=[]
 for j in range(n):
    x=R.choice([I,A,B]);changed=R.randrange(3)==0;y=R.choice([I,A,B]) if changed else x;sign=R.choice([-1,1])
    v.append(x if sign==1 else inv(x));u.append(y if sign==1 else inv(y));true_bad.append(changed)
 out=Z
 for j in range(n):
    a=minus(u[j],v[j]);assert true_bad[j] or a==Z
    term=mul(mul(prod(u[:j]),a),prod(v[j+1:]));out=plus(out,term);flags+=a!=Z
 assert minus(prod(u),prod(v))==out;checks+=1
# Actual cell lower and upper coordinates, midpoint-owned bond endpoints and all face corners.
geom=0
for H in (2,4,8,16):
 for _ in range(500):
    lo=[R.randrange(-40,41) for i in range(4)];width=[R.randrange(H,4*H+1) for i in range(4)];a=R.randrange(4)
    x=[lo[i]+R.randrange(width[i]+(i!=a)) for i in range(4)];y=x[:];y[a]+=1
    assert all(lo[i]<=x[i]<=lo[i]+width[i] and lo[i]<=y[i]<=lo[i]+width[i] for i in range(4))
    b,c=R.sample(range(4),2);p=[lo[i]+R.randrange(width[i]+(i not in (b,c))) for i in range(4)]
    for r,s in product((0,1),repeat=2):
      q=p[:];q[b]+=r;q[c]+=s
      assert sum(abs(q[i]-x[i]) for i in range(4))<=16*H+4
    geom+=1
print(f'PASS {checks} exact ordered raw/repaired telescopes ({flags} nonzero physical occurrences); {geom} true owner rectangular corner geometry checks')
