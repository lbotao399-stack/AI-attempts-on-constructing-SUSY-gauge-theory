from itertools import product
from functools import lru_cache
@lru_cache(None)
def records(w):
    if not w:
        return [((), (), 1)]
    i,*tail=w
    res=[]
    for opens,pairs,sign in records(tuple(tail)):
        res.append(((i,)+opens,pairs,sign))
        for k,j in enumerate(opens):
            res.append((opens[:k]+opens[k+1:],((i,j),)+pairs,sign*(-1)**k))
    return res
def parity(before,after):
    assert len(before)==len(after) and set(before)==set(after)
    loc={v:i for i,v in enumerate(before)}
    return (-1)**sum(loc[i]>loc[j] for k,i in enumerate(after) for j in after[k+1:])
count=case=0
for n in range(9):
    w=tuple(range(n))
    for opens,pairs,sgn in records(w):
        assert parity(w,opens+tuple(q for p in pairs for q in p))==sgn
        count+=1
        for c in product(range(2),repeat=n):
            if any(c[i]!=c[j] for i,j in pairs): continue
            iw=tuple(tuple(i for i in w if c[i]==g) for g in range(2))
            ow=tuple(tuple(i for i in opens if c[i]==g) for g in range(2))
            pp=tuple(tuple(p for p in pairs if c[p[0]]==g) for g in range(2))
            lsgn=1
            for a,b,p in zip(iw,ow,pp):
                matches=[s for o,r,s in records(a) if o==b and r==p]
                assert len(matches)==1
                lsgn*=matches[0]
            assert sgn==parity(w,sum(iw,()))*parity(opens,sum(ow,()))*lsgn
            case+=1
print(f'PASS original recursion {count} records, {case} genuine two-component restricted sign identities.')
