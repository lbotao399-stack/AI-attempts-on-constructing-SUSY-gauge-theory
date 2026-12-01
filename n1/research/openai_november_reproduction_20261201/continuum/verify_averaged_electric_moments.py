"""Exact rational replay of polar exponential identity and averaged forms."""
from fractions import Fraction as Q
from itertools import product
from random import Random
from operator import mul
from functools import reduce

def diag(a):
    return [[v if i == j else Q(0) for j in range(len(a))] for i,v in enumerate(a)]

def mm(a,b):
    return [[sum(u*v for u,v in zip(x,y)) for y in zip(*b)] for x in a]

def mp(a,n):
    return reduce(mm, (a for _ in range(n)), diag([Q(1)]*len(a)))

def trace(a):
    return sum(row[i] for i,row in enumerate(a))

def qform(x,a,y):
    return sum(x[i]*y[j]*u for i,row in enumerate(a) for j,u in enumerate(row))

rng=Random(2354)
ncheck=0
for d,horizon in product((2,3,4),range(2,15)):
    v=[Q(1,j+1) for j in range(d)]
    ks, k, ki = diag(v), diag([x*x for x in v]), diag([x**-2 for x in v])
    m=mp([[Q(rng.randrange(-7,8),7) for _ in range(d)] for _ in range(d)],1)
    m=[[Q(i==j)+sum(m[k][i]*m[k][j] for k in range(d)) for j in range(d)] for i in range(d)]
    a=mp(m,2)
    x=mm(ks,mm(a,ks))
    t=mm(m,mm(k,m))
    assert trace(mp(x,horizon))==trace(mp(t,horizon))
    assert trace(mm(ki,mp(x,horizon)))==trace(mm(a,mp(t,horizon-1)))
    assert trace(mm(ki,mp(x,horizon)))<=trace(a)*trace(mp(x,horizon-1))
    ncheck+=3

for d,count in product((2,3,4),range(1,14)):
    gs=[]; rs=[]
    for _ in range(count):
        r=[Q(rng.randint(2,23),5) for _ in range(d)]
        p=list(range(d)); rng.shuffle(p)
        s=[[Q(rng.choice((-1,1)) if j==p[i] else 0) for j in range(d)] for i in range(d)]
        gs.append(diag([x*x for x in r]))
        rs.append(mm(diag(r),mm(s,diag(r))))
    g=[[sum(t[i][j] for t in gs)/count for j in range(d)] for i in range(d)]
    r=[[sum(t[i][j] for t in rs)/count for j in range(d)] for i in range(d)]
    for _ in range(30):
        v=[Q(rng.randrange(-11,12),5) for _ in range(d)]
        w=[Q(rng.randrange(-11,12),7) for _ in range(d)]
        assert qform(v,r,w)**2<=qform(v,g,v)*qform(w,g,w)
        ncheck+=1
print(f"{ncheck} exact kinetic trace and averaged defect form checks passed")

# Odd Clifford words with local support anticommute off overlaps.
# On the overlap graph, check the exact coherent norm inequality.
def jw(v, i):
    out=[Q(0)]*len(v)
    for k,a in enumerate(v):
        phase=(-1)**((k & ((1<<i)-1)).bit_count())
        out[k^(1<<i)]=phase*a
    return out

checks=0
for sites in range(2,8):
    n=1<<sites
    for _ in range(16):
        v=[Q(rng.randrange(-3,4),7) for _ in range(n)]
        all_l=[]
        for i in range(sites):
            x,y=Q(rng.randrange(-3,4),5), Q(rng.randrange(-3,4),5)
            all_l.append([x*a+y*b for a,b in zip(jw(v,i),jw(v,(i+1)%sites))])
        coherent=sum(sum(entries)**2 for entries in zip(*all_l))
        local=sum(sum(a*a for a in t) for t in all_l)
        degree=max(sum(bool({i,(i+1)%sites} & {j,(j+1)%sites}) for j in range(sites)) for i in range(sites))
        assert coherent<=degree*local
        checks+=1
print(f"{checks} exact coherent odd-overlap norm checks passed")
