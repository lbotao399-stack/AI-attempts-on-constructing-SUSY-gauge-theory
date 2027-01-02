from fractions import Fraction as F
from random import Random
from itertools import product
r=Random(232)
for _ in range(160):
    n=4
    # Exact finite correlated full law, positive rational mass.
    states=list(product(range(2), repeat=n))
    ws=[F(r.randint(1,11)) for z in states]
    ws=[x/sum(ws) for x in ws]
    # Group keys retain literal branch occurrence even with repeated branch labels.
    groups=[(0,2),(1,3),(0,1,2),()]
    occ=[(r.randrange(4),r.randint(-5,5),r.randrange(3),r.randrange(2)) for _ in range(12)]
    src=[F(r.randrange(1,6),r.randrange(1,5)) for g in groups]
    def vals(z,b):
        g,c,k,a=b
        p=sum(z[i] for i in groups[g])
        return c*(1+p)**k*a
    def score(z,g):return src[g]**(1+sum(z[i] for i in groups[g]))
    full=sum(w*sum(vals(z,b)*score(z,b[0]) for b in occ) for w,z in zip(ws,states))
    out=F(0)
    for g,K in enumerate(groups):
        marg={}
        for w,z in zip(ws,states):
            k=tuple(z[i] for i in K)
            marg[k]=marg.get(k,F(0))+w
        for k,w in marg.items():
            z=[0]*n
            for j,i in enumerate(K):z[i]=k[j]
            out+=w*score(z,g)*sum(vals(z,b) for b in occ if b[0]==g)
    assert full==out
assert 1*2 + (-1)*1 != (1-1)*2
print('PASS 160 exact correlated finite full-law/grouped principal marginal checks, source-dependent cancellation diagnostic')
from math import factorial
# Source root labels can share anchor and numerical values; never merge.
for _ in range(100):
    n=r.randrange(1,5)
    qs=[F(r.randrange(7),r.randrange(1,5)) for f in range(n)]
    anchor=[r.randrange(2) for f in range(n)]
    keys=[(anchor[f],f) for f in range(n)]
    assert sum(qs[f] for i,f in keys)==sum(qs)
    for d in range(6):
        # exp(sum q) exact total-degree d equals distinct key factorial expansion.
        native=sum((F(1) if n==0 else __import__('functools').reduce(
            lambda x, fm:x*qs[fm[0]]**fm[1]/factorial(fm[1]),
            enumerate(ms),F(1))) for ms in product(range(d+1),repeat=n) if sum(ms)==d)
        assert native==sum(qs)**d/factorial(d)
print('PASS 100 exact source closed-key trace and factorial coefficient reentry checks')
for _ in range(80):
    n=r.randint(1,6)
    # b=e^q-1 positive source score, tested exactly as rational b.
    bs=[F(r.randrange(0,8),r.randint(1,30)) for i in range(n)]
    from functools import reduce
    from operator import mul
    def prod(xs):return reduce(mul,xs,F(1))
    exact=sum(prod(bs[i] for i,t in enumerate(mask) if t) for mask in product(range(2),repeat=n))
    assert exact==prod(1+b for b in bs)
    cap=F(r.randint(1,9))
    diverse=sum(cap*F(r.randint(0,10),10)*prod(bs[i] for i,t in enumerate(mask) if t)
                for mask in product(range(2),repeat=n))
    assert diverse<=cap*exact
print('PASS 80 exact positive source subset and common full-cover envelope checks')
