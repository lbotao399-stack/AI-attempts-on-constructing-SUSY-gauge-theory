"""Exact fractional coherent profile/layer-cake bookkeeping checks."""
from fractions import Fraction as Q
from random import Random
rng=Random(78078)
def C(v,n):return [v[2*k+1] for k in range(n)]
def dot(v,q):return sum(a*b for a,b in zip(v,q))

for trial in range(500):
    sizes=[128,64,32,16,8,4,2];J=len(sizes)
    # A profile is born at b and follows literal crossing restriction until a.
    profiles=[]
    for v in range(rng.randrange(1,30)):
        b=rng.randrange(J);a=rng.randrange(b,J)
        K=rng.randrange(1,5);radius=K*2**(a-b)
        x=rng.randrange(sizes[b])
        start=[max(Q(0),Q(1)-Q(abs(i-x),radius)) for i in range(sizes[b])]
        vals={b:start}
        for j in range(b+1,a+1):vals[j]=C(vals[j-1],sizes[j])
        profiles.append((b,a,vals))
    fs=[[max([vals[j][i] for b,a,vals in profiles if b<=j<=a]+[Q(0)]) for i in range(n)] for j,n in enumerate(sizes)]
    levels=sorted({Q(0),Q(1)}|{v for f in fs for v in f})
    D=[fs[0]]+[[a-b for a,b in zip(fs[j],C(fs[j-1],sizes[j]))] for j in range(1,J)]
    q=[[rng.randrange(-10,11) for i in range(n)] for n in sizes]
    O=[{i for i in range(n) if rng.randrange(23)==0} for n in sizes]
    # Reconstructed weighted q and synthetic arbitrary density transport flux.
    gsum=[[Q(0)]*n for n in sizes];rhs=Q(0)
    for lo,hi in zip(levels,levels[1:]):
        u=(lo+hi)/2;du=hi-lo
        f=[[int(v>=u) for v in f] for f in fs]
        ds=[f[0]]+[[a-b for a,b in zip(f[j],C(f[j-1],sizes[j]))] for j in range(1,J)]
        I=[0]*sizes[0];F=f[0][:]
        def positive_origin(j,k):
            return next(v for v,(b,a,vals) in enumerate(profiles) if b==j and vals[j][k]>=u)
        tags={k:positive_origin(0,k) for k,v in enumerate(F) if v}
        for j,n in enumerate(sizes):
            assert F==[a-b for a,b in zip(f[j],I)]
            assert set(tags)=={k for k,v in enumerate(F) if v}
            # Negative births immediately park on expired origin's restricted support.
            A=set()
            for k,v in enumerate(F):
                if not v:continue
                if v<0 or j==J-1 or profiles[tags[k]][1]==j or k in O[j]:
                    A.add(k)
                    if v>0:
                        a=profiles[tags[k]][1]
                        assert j==a or k in O[j] or j==J-1
            G=[v if k in A else 0 for k,v in enumerate(F)]
            R=[v-g for v,g in zip(F,G)]
            gsum[j]=[v+du*g for v,g in zip(gsum[j],G)]
            rhs+=du*dot(G,q[j])
            if j==J-1:assert not any(R);break
            Cr=C(R,sizes[j+1])
            rhs+=du*(dot(R,q[j])-dot(Cr,q[j+1]))
            # Reset and restrict reference.
            I=C([f[j][k] if k in A else I[k] for k in range(n)],sizes[j+1])
            newtags={}
            for k,(r,d) in enumerate(zip(Cr,ds[j+1])):
                assert not(r and d and r==d)
                if r and not d:newtags[k]=tags[2*k+1]
                if d and not r:
                    if d>0:newtags[k]=positive_origin(j+1,k)
                    else:
                        # A negative birth must have a just-expired profile.
                        assert any(a==j and vals[j][2*k+1]>=u for b,a,vals in profiles)
                        newtags[k]=-1
            tags=newtags;F=[r+d for r,d in zip(Cr,ds[j+1])]
    assert all(abs(v)<=1 for g in gsum for v in g)
    assert rhs==sum(dot(d,qq) for d,qq in zip(D,q))
print("PASS 500 exact fractional coherent-profile layer-cake ledgers, origin births, expiry and signed support budgets.")
print("Artificial finite flux identity only; actual passing-read geometry and physical flux probability remain separate.")
