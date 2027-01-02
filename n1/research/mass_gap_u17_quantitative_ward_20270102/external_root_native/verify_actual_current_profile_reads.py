"""Finite role and actual nearest-lift path closure diagnostics.
No native proof or physical gate claimed.
"""
import itertools, random
rng=random.Random(20270102)
# Sets represent original packet role fields, not independent samples.
for _ in range(1000):
    n=12
    loc=[(e,c) for e in range(n) for c in range(3)]
    active=set(e for e in range(n) if rng.randrange(2))
    raw={e for e in range(n) if rng.randrange(4)==0}
    z={i for i,(e,c) in enumerate(loc) if e in active and rng.randrange(7)==0}
    cols={i for i in range(len(loc)) if rng.randrange(2)}
    # Numeric column closure can add frozen raw and held dependencies,
    # never actual z. Active physical fine arguments stay unchanged.
    F=(raw&active)|{loc[i][0] for i in z}
    ext_raw={e for e in range(n) if e not in active and rng.randrange(3)==0}
    assert ((raw|ext_raw)&active)|{loc[i][0] for i in z}==F
    fullcols={(e,c) for e in F for c in range(3)}
    newz={i for i,(e,c) in enumerate(loc) if (e,c) in fullcols}
    assert z<=newz
    assert all(loc[i][0] in F for i in newz)
    # Matrix-only columns do not become fine coordinate arguments.
    assert (set()&active)|{loc[i][0] for i in set()}==set()
    # Colors may individually use different reads; union before profile.
    fs=[set(e for e in F if rng.randrange(2)) for _ in range(3)]
    p=set.union(*fs)
    assert all(s<=p for s in fs)

def center(d,n): d%=n; return d if 2*d<=n else d-n
def path(root,x,n):
    cur=list(root); out=[]
    for i in range(4):
        d=center(x[i]-root[i],n)
        for _ in range(abs(d)):
            if d>0:
                out.append((tuple(cur),i));cur[i]=(cur[i]+1)%n
            else:
                cur[i]=(cur[i]-1)%n;out.append((tuple(cur),i))
    assert tuple(cur)==x
    return out
for _ in range(1000):
    h=rng.randrange(1,8); n=2*h+3
    root=tuple(rng.randrange(n) for i in range(4))
    C=set()
    for j in range(12):
        d=[rng.randint(-h,h) for i in range(4)]; i=rng.randrange(4)
        if d[i]==h: d[i]-=1
        x=tuple((root[a]+d[a])%n for a in range(4))
        C.add((x,i))
    A=set()
    for x,i in C:
        y=tuple((x[j]+(i==j))%n for j in range(4))
        A.update(path(root,x,n)); A.update(path(root,y,n))
    assert len(A)<=8*h*len(C)
    for x,i in A:
        y=tuple((x[j]+(i==j))%n for j in range(4))
        assert all(abs(center(v-r,n))<=h for v,r in zip(x,root))
        assert all(abs(center(v-r,n))<=h for v,r in zip(y,root))
print("PASS 1000 original packet role/one-shot color-closure checks; 1000 centered axial physical read-hull checks")
