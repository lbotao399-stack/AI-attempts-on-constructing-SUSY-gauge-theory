"""Exact rational checks; auxiliary finite algebra, not a Wilson gauge integral."""
from fractions import Fraction as F
from itertools import combinations
from math import prod
import json


def pf(a):
    if not a:
        return F(1)
    return sum(((-1)**(j+1)*a[0][j]*pf(
        [[a[u][v] for v in range(1,len(a)) if v!=j]
         for u in range(1,len(a)) if u!=j]) for j in range(1,len(a))),F(0))


def blocks(ds):
    a=[[F(0) for _ in range(2*len(ds))] for _ in range(2*len(ds))]
    for i,d in enumerate(ds):
        a[2*i][2*i+1]=F(d); a[2*i+1][2*i]=-F(d)
    return a


def mm(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]


def es(ds):
    e=[F(1)]
    for d in ds:
        e.append(F(0))
        for j in range(len(e)-1,0,-1): e[j]+=d*e[j-1]
    return e


def main():
    n=4; r=F(1,2); ac=blocks([1]*n)
    o=[[F(i==j) for j in range(2*n)] for i in range(2*n)]
    for i,j in [(0,2),(1,6),(3,4)]:
        rot=[[F(u==v) for v in range(2*n)] for u in range(2*n)]
        rot[i][i]=rot[j][j]=F(3,5); rot[i][j]=F(4,5); rot[j][i]=-F(4,5)
        o=mm(rot,o)
    assert mm(o,list(zip(*o)))==[[F(i==j) for j in range(2*n)] for i in range(2*n)]
    checked=0; cases=[]
    for ds in [(0,0,0,0),(-1,0,0,0),(-2,0,0,0),(-F(7,8),0,0,0),
               (3,-5,F(1,7),2)]:
        for rotate in [False,True]:
            delta=blocks(ds)
            if rotate: delta=mm(mm(o,delta),list(zip(*o)))
            a=[[ac[i][j]+delta[i][j] for j in range(2*n)] for i in range(2*n)]
            e=es([abs(F(d)) for d in ds if d]); p=pf(a)
            envelope=abs(p)
            for size in range(0,2*n+1,2):
                k=size//2; bound=sum(e[:min(len(e),n-k+1)])
                for insertions in combinations(range(2*n),size):
                    complement=[j for j in range(2*n) if j not in insertions]
                    val=abs(pf([[a[i][j] for j in complement] for i in complement]))
                    assert val<=bound
                    envelope=max(envelope,r**size*val); checked+=1
            br=max(r**(2*k)*sum(e[:min(len(e),n-k+1)]) for k in range(n+1))
            assert envelope<=br and abs(p-1)<=sum(e)-1
            assert pf([])==1  # full saturation, including zero-vacuum fibers
            cases.append({'delta_pairs':list(map(str,ds)),'rotated':rotate,
                          'p':str(p),'M':str(envelope),'B':str(br)})
    spectral_checks=0
    for ds in [(0,F(1,100),1,3),(-F(1,8),F(1,4),2,4),(0,0,0,0)]:
        a=mm(mm(o,blocks(ds)),list(zip(*o)))
        sig=sorted(map(abs,map(F,ds)),reverse=True)
        spectral=prod(max(x,r*r) for x in sig)
        for size in range(0,2*n+1,2):
            for ins in combinations(range(2*n),size):
                comp=[i for i in range(2*n) if i not in ins]
                val=abs(pf([[a[i][j] for j in comp] for i in comp]))
                assert val<=prod(sig[:n-size//2])
                assert r**size*val<=spectral
                spectral_checks+=1
    # Exact correlated finite mixture, pc=1, all remaining pair eigenvalues=1.
    atoms=[(F(1,2),F(1)),(F(1,8),F(0)),(F(1,8),F(1,8)),
           (F(1,8),F(-1,8)),(F(1,8),F(-1))]
    a=sum(w*abs(p) for w,p in atoms)
    s=sum(w*(max(abs(p),r*r)-abs(p)) for w,p in atoms)
    b=sum(2*w*max(-p,0) for w,p in atoms)
    z=sum(w*p for w,p in atoms); zm=sum(w*max(abs(p),r*r) for w,p in atoms)
    assert z==a-b and zm/z==(a+s)/(a-b)
    assert zm/z==F(23,12)
    # Negative control: source and absolute budgets stay finite at Z=0.
    cancelled=[(F(1,2),F(1)),(F(1,2),F(-1))]
    assert sum(w*p for w,p in cancelled)==0
    assert sum(w*abs(p) for w,p in cancelled)==1
    print(json.dumps({'exact_minor_checks':checked,'exact_spectral_checks':spectral_checks,'cases':cases,
                      'mixture':{k:str(v) for k,v in dict(a=a,s=s,b=b,Z=z,ZM=zm,ratio=zm/z).items()},
                      'cancelled_denominator_detected':True},indent=2))

if __name__=='__main__': main()
