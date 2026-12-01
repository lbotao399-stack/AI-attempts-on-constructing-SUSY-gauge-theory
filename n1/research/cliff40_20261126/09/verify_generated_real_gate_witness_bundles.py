"""Exact finite controls for actual native shared-watch payment algebra."""
from fractions import Fraction as F
from itertools import product, combinations
from random import Random

r = Random(143208)
one = {0: F(1)}

def add(a,b):
    c=a.copy()
    for k,v in b.items():
        c[k]=c.get(k,0)+v
    return {k:v for k,v in c.items() if v}

def scale(a,s): return {k:s*v for k,v in a.items() if s*v}

def mul(a,b):
    c={}
    for x,u in a.items():
        for y,v in b.items():
            if x&y: continue
            n=sum((y&((1<<i)-1)).bit_count() for i in range(8) if x>>i&1)
            j=x|y
            c[j]=c.get(j,0)+(-1)**n*u*v
    return {k:v for k,v in c.items() if v}

def fold(items):
    x=one
    for y in items: x=mul(x,y)
    return x

def random_even():
    return {j:F(r.randrange(-3,4),r.randrange(1,5)) for j in r.sample([k for k in range(256) if k.bit_count()%2==0],5)}

def norm(a): return sum(abs(v) for v in a.values())

counts={}
# First failed indicator is a true partition, including empty W.
count=0
for n in range(10):
    for p in product((0,1),repeat=n):
        g=int(all(p)); first=[(1-p[i])*int(all(p[:i])) for i in range(n)]
        assert g+sum(first)==1
        assert all(f==0 or p[i]==0 for i,f in enumerate(first))
        count+=1
counts["first-witness partitions"]=count
# Full selected even exterior product, true signs/collisions and arbitrary shared witness indices.
count=collision=0
for _ in range(420):
    n=r.randrange(1,5); witnesses=list(range(4))
    W=[sorted(r.sample(witnesses,r.randrange(1,4))) for _ in range(n)]
    p={q:r.randrange(2) for q in witnesses}
    rows=[]; true=[]
    for a in range(n):
        F_a=random_even(); A=scale(random_even(),r.randrange(2))
        C=add(F_a,scale(A,-1)); true.append(F_a)
        g=int(all(p[q] for q in W[a]))
        options=[("M",None,A),("E",None,scale(C,g))]
        for i,q in enumerate(W[a]):
            options.append(("D",q,scale(C,(1-p[q])*int(all(p[j] for j in W[a][:i])))))
        s={}
        for _,__,x in options:s=add(s,x)
        assert s=={k:v for k,v in F_a.items() if v}
        rows.append(options)
    summed={}
    for choices in product(*rows):
        actual=fold(x for _,__,x in choices)
        direct=[]; bundles={}
        for typ,q,x in choices:
            if typ=="D":
                bundles.setdefault(q,[]).append(x)
            else: direct.append(x)
        grouped=fold(direct+[fold(v) for v in bundles.values()])
        assert grouped==actual
        if actual:
            assert all(p[q]==0 for q in bundles)
            if any(len(v)>1 for v in bundles.values()):collision+=1
        summed=add(summed,grouped)
    assert summed==fold(true)
    count+=1
counts["joint even exterior products"]=count
assert collision>0
counts["nonzero shared-witness choices"]=collision
# Exact positive bundle counting, no same-label repetitions.
for _ in range(650):
    n=r.randrange(9); bs=[F(r.randrange(6),r.randrange(1,6)) for i in range(n)]
    all_nonempty=F(0)
    for k in range(1,n+1):
        for J in combinations(range(n),k):
            w=F(1)
            for i in J:w*=bs[i]
            all_nonempty+=w
    total=F(1)
    for b in bs:total*=1+b
    assert all_nonempty==total-1
counts["bundle subset sums"]=650
# One same alarm, collisions including O=D: use exact ninth-root proxy q=h^(1/8).
for _ in range(1400):
    universe=list(range(r.randrange(1,13)))
    O={i for i in universe if r.randrange(2)}
    D={i for i in universe if r.randrange(2)}
    q=F(r.randrange(0,11),10)
    assert q**(2*len(O|D))<=q**(len(O)+len(D))
    # Union real-read costs never multiply shared read sets.
    R={i:{j for j in universe if r.randrange(2)} for i in universe}
    read=set().union(*(R[i] for i in O|D))
    assert len(read)<=sum(len(R[i]) for i in O)+sum(len(R[i]) for i in D)
counts["union-event and held-read controls"]=1400
# Periodic geometry: base anchors and candidate witnesses, each inflated union
# stays in one fixed-radius torus ball even for wrapping/saturated balls.
for _ in range(250):
    n=r.randrange(3,19); B=r.randrange(1,6); c=r.randrange(1,4); p=r.randrange(1,4)
    q=tuple(r.randrange(n) for _ in range(4))
    anchors=[tuple((u+r.randrange(-c*B,c*B+1))%n for u in q) for _ in range(20)]
    def dist(x,y):return max(min(abs(u-v),n-abs(u-v)) for u,v in zip(x,y))
    for a in anchors:
        assert dist(a,q)<=c*B
        for _ in range(12):
            y=tuple((u+r.randrange(-p*B,p*B+1))%n for u in a)
            assert dist(a,y)<=p*B
            assert dist(q,y)<=(c+p)*B
counts["periodic complete-support controls"]=250*20*12
print("PASS",counts)
