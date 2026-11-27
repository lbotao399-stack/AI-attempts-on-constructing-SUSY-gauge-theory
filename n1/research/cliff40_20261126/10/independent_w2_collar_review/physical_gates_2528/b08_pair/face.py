from fractions import Fraction as F
from itertools import product
from os import environ
REVERSE=environ.get("B08_REFLECTED")=="yes"
N=36
zero=(F(1),F(0));q=(F(0),F(1))
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def inv(a):return (a[0],-a[1])
H=(35,1,0,0); E=(12,0,0,0)
def base(x,j):
    k=tuple(t%N for t in x)
    if (k,j)==((24,1,0,0),0): return (F(3,5),F(4,5))
    return q if ((k,j)==(H,0) or (j==1 and k[0] in (12,13) and k[1] in (34,35,0,1,2) and k[2:]==(0,0))) else zero
def link(x,j):
    if not REVERSE:return base(x,j)
    t,*r=x
    if j==0:return inv(base((24-t-1,*r),j))
    return base((24-t,*r),j)
def path(x,ds):
    x=list(x); p=zero
    for j,s in ds:
        if s<0:x[j]-=1
        u=link(x,j); p=mul(p,u if s>0 else inv(u))
        if s>0:x[j]+=1
    return p
def clique(x):
    out={}
    for a in range(4):
        for b in range(a+1,4):
            pol=[((a,1),(b,1),(a,-1),(b,-1)),((b,1),(a,-1),(b,-1),(a,1)),((a,-1),(b,-1),(a,1),(b,1)),((b,-1),(a,1),(b,1),(a,-1))]
            z=sum(path(x,p)[1] for p in pol)/2
            if z:out[a,b]=z
    return out
source=clique((0,0,0,0))
arms={t:{x:clique((t,*x)) for x in product(range(-4,5),range(-2,3),range(-2,3)) if clique((t,*x))} for t in (11,12,13)}
def gm(a,b):return a^b,(-1)**sum((a>>i)&(b>>j)&1 for i in range(4) for j in range(i))
def gp(seq):
    a,k=0,1
    for b in seq:
        a,l=gm(a,b);k*=l
    return a,k
def deck(cla,kind):
    X=[]
    for (a,b),v in cla.items():
        i=(1<<a)|(1<<b)
        if kind=='c': X.append((i,v))
        elif kind=='tau' and a==0:
            k,l=gp((1,i));X.append((k,v*l))
        elif kind=='r' and a!=0:
            k,l=gp((1,i));X.append((k,v*l))
    return X
if __name__=='__main__':
    print('source', source)
    for t,slot in arms.items(): print('sink',t,slot)

def wilson_price():
    defects=[]
    for t in (11,12,13,24,35):
        for x1 in range(-3,4):
            for i in (0,1):
                x=(t,x1,0,0)
                if link(x,i)!=zero: defects.append((x,i))
    assert len(defects)==12
    idx=set()
    for x,i in defects:
        for j in range(4):
            if j==i: continue
            idx.add((tuple(k%N for k in x),min(i,j),max(i,j)))
            xm=tuple((v-(i0==j))%N for i0,v in enumerate(x))
            idx.add((xm,min(i,j),max(i,j)))
    S=sum(1-path(x,((i,1),(j,1),(i,-1),(j,-1)))[0] for x,i,j in idx)
    assert S==F(292,5)
    h=zero
    for t in range(N):h=mul(h,link((t,1,0,0),0))
    assert h==(F(-4,5),F(-3 if REVERSE else 3,5))
    return S
