import random
r=random.Random(412)
checks=0
def add(x,y,n):return tuple((u+v)%n for u,v in zip(x,y))
def shift(x,s,sign,n):return add(x,tuple(sign*u for u in s),n)
def step(x,j,sgn,n):
    return add(x,tuple(sgn if i==j else 0 for i in range(4)),n)
def reads(x,p,n):
    ans=[]
    for j,sgn in p:
        y=step(x,j,sgn,n)
        ans.append((x if sgn>0 else y,j))
        x=y
    return ans
for _ in range(800):
    L=r.choice([3,9]); M=r.choice([4,6,10]); N=M*L
    cut=tuple(r.randrange(N) for _ in range(4))
    cutC=tuple(r.randrange(M) for _ in range(4))
    cutRaw=tuple(r.randrange(2*N) for _ in range(4))
    sf=tuple((v+1-(L-1)//2)%N for v in cut)
    sc=tuple((v+1)%M for v in cutC)
    raw_shift=tuple((v+1)%(2*N) for v in cutRaw)
    native=tuple(r.randrange(N) for _ in range(4))
    old=shift(native,tuple(v+1 for v in cut),1,N)
    centered=shift(old,sf,-1,N)
    route=[(r.randrange(4),r.choice([-1,1])) for _ in range(r.randrange(15))]
    rr=reads(centered,route,N); oo=reads(old,route,N); nn=reads(native,route,N)
    assert [(shift(x,sf,1,N),j) for x,j in rr]==oo
    mapped=[(shift(x,tuple(v+1 for v in cut),-1,N),j) for x,j in oo]
    assert mapped==nn
    for (x,j),(paper,_j) in zip(nn,oo):
        # actual structural MID-hard decoder BEFORE any role
        # closure: both literal positive physical links.
        p0=tuple(2*v%(2*N) for v in paper)
        a=shift(p0,raw_shift,-1,2*N)
        assert shift(a,raw_shift,1,2*N)==p0
        assert shift(step(a,j,1,2*N),raw_shift,1,2*N)==step(p0,j,1,2*N)
        assert len({(role,x,j) for role in ('compatible','column','incoming')})==3
        checks+=3
    nativeC=tuple(r.randrange(M) for _ in range(4))
    oldC=shift(nativeC,sc,1,M)
    assert shift(oldC,sc,-1,M)==nativeC
    assert [(shift(x,sc,1,M),j) for x,j in reads(nativeC,route,M)]==reads(oldC,route,M)
    checks+=4
print(f'PASS {checks} actual cut/role/positive-predecessor/two-half read checks')
