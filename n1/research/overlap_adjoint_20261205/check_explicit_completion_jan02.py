from itertools import product,permutations
from random import Random
from fractions import Fraction as Q
rng=Random(997)
def step(v,a,s,n):return tuple((x+s*(j==a))%n for j,x in enumerate(v))
def ap(n,c,v,path):
    out=1
    for a,s in path:
        p=step(v,a,s,n);base=v if s==1 else p
        if base[a]==c[a]:out=-out
        v=p
    return out,v
def sgn(c,v):return (-1)**sum(x>y for x,y in zip(v,c))
def transform(n,t,perm,sg,v):
    out=list(t)
    for a in range(4):out[perm[a]]=(out[perm[a]]+sg[a]*v[a])%n
    return tuple(out)
ct=ct2=0
for n in [2,3,4,5,9]:
    for j in range(500):
        c,d,v,t=[tuple(rng.randrange(n) for _ in range(4)) for i in range(4)]
        p=[(rng.randrange(4),rng.choice((-1,1))) for i in range(20)] + [(j%4,1)]*n
        ac,w=ap(n,c,v,p);ad,w2=ap(n,d,v,p)
        assert w==w2 and ac*ad==sgn(c,v)*sgn(d,v)*sgn(c,w)*sgn(d,w)
        ct+=1
        perm=rng.choice(list(permutations(range(4))));sign=rng.choice(list(product((-1,1),repeat=4)))
        pulled=tuple(((c[perm[a]]-t[perm[a]]) if sign[a]==1 else (t[perm[a]]-c[perm[a]]-1))%n for a in range(4))
        a1,v1=ap(n,pulled,v,p)
        a2,v2=ap(n,c,transform(n,t,perm,sign,v),[(perm[a],s*sign[a]) for a,s in p])
        assert a1==a2 and v2==transform(n,t,perm,sign,v1);ct2+=1
# Exact finite exterior occupation graph displacement, two occupied+two empty.
# eD on ket via commuting nilpotent creation/removal; ordinary state ordering.
def add(a,b):
    out=a.copy()
    for i,c in b.items():out[i]=out.get(i,Q(0))+c
    return {i:c for i,c in out.items() if c}
def scale(a,c):return {i:x*c for i,x in a.items() if x*c}
def op(v,create,remove):
    out={}
    for m,x in v.items():
        if not m>>remove&1:continue
        s=(-1)**((m&((1<<remove)-1)).bit_count());w=m^(1<<remove)
        if w>>create&1:continue
        s*=(-1)**((w&((1<<create)-1)).bit_count());w^=1<<create
        out[w]=out.get(w,Q(0))+s*x
    return {i:c for i,c in out.items() if c}
def D(v,A):
    out={}
    for i in range(2):
        for j in range(2):out=add(out,scale(op(v,2+i,j),A[i][j]))
    return out
def expD(v,A):return add(add(v,D(v,A)),scale(D(D(v,A),A),Q(1,2)))
for k in range(500):
    A,B=[[[Q(rng.randrange(-7,8),rng.randrange(1,6)) for j in range(2)] for i in range(2)] for _ in range(2)]
    AB=[[A[i][j]-B[i][j] for j in range(2)] for i in range(2)]
    v={3:Q(1)}
    assert expD(v,A)==expD(expD(v,B),AB)
    # More general noncommuting ordered interaction after graph change.
    assert op(expD(v,A),0,2)==op(expD(expD(v,B),AB),0,2)
print('PASS',ct,'AP chart ratio/winding,',ct2,'physical pulled signed cut, 500 exact CAR reentry tests')
