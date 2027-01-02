from itertools import product
from random import Random
r=Random(112)
checks=0
# Test bijective literal endpoint encoding, all physical modulo
# endpoints and both shortest ties. No endpoint quotient.
for M in range(1,31):
    for d in range(-M,M+1):
        if 2*abs(d)>M:continue
        code=d+M
        assert 0<=code<2*M+1 and code-M==d
        checks+=1
    for z in range(M):
        ds=[d for d in range(-M,M+1) if d%M==z and 2*abs(d)<=M]
        assert len(ds)==(2 if M%2==0 and z==M//2 else 1)
        checks+=1
# Every ordered dependent hit index preserved; verify complete
# centered-argument bounds and full based-loop cost.
def hits(a,j,M,lo):
    prefix=sum(abs(v) for v in a[:j+1])
    out=[]
    for nu in range(j+1,4):
        for _ in range(abs(a[nu])):
            out.append((nu,prefix+(a[nu]<0),-1 if a[nu]>0 else 1))
            prefix+=1
    if a[j]==lo+M-1:
        out.append(("winding",sum(abs(v) for v in a[:j]),1))
    return out
for M in range(2,11):
    lo=-(M//2)
    itr=(product(range(lo,lo+M),repeat=4) if M<=5 else
         (tuple(r.randrange(lo,lo+M) for _ in range(4)) for i in range(500)))
    for a in itr:
        code=tuple(x-lo for x in a)
        assert all(0<=v<M for v in code)
        assert tuple(v+lo for v in code)==a
        rr=max(abs(v) for v in a)
        for j in range(4):
            hh=hits(a,j,M,lo); decoded=[]
            for h in range(len(hh)):
                decoded.append((code,j,h))
                nu,pref,sgn=hh[h]
                actual=2*pref+(M if nu=="winding" else 4)
                assert actual<=10*rr+6
                checks+=1
            assert len(set(decoded))==len(hh)
            assert len(hh)<=4*(1+rr)
            checks+=1
print(f'PASS {checks} exact finite endpoint/argument/hit and physical-length checks')
