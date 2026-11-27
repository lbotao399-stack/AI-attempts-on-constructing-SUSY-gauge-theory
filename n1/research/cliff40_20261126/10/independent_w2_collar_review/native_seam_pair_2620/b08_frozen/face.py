from fractions import Fraction as F
from itertools import product
N=36
zero=(F(1),F(0));q=(F(3,5),F(4,5))
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def inv(a):return (a[0],-a[1])
H=(35,1,0,0); E=(12,0,0,0)
def link(x,j):
    k=tuple(t%N for t in x)
    return q if ((k,j)==(H,0) or (k,j)==(E,1) or (k,j)==((11,0,0,0),1)) else zero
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
arms={t:{x:clique((t,*x)) for x in product(range(-2,3),repeat=3) if clique((t,*x))} for t in (11,12,13)}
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
    idx=set()
    defects=((H,0),(E,1),((11,0,0,0),1))
    for x,i in defects:
        for j in range(4):
            if i==j:continue
            p=x
            z=tuple((v-(k==j))%N for k,v in enumerate(x))
            for v in [p,z]:idx.add((v,min(i,j),max(i,j)))
    S=F(0); nz=0
    for x,i,j in idx:
        a=1-path(x,((i,1),(j,1),(i,-1),(j,-1)))[0]
        if a:nz+=1
        S+=a
    assert len(idx)==17 and nz==16 and S==F(32,5)
    return S
if __name__=='__main__':print("exact native Wilson action",wilson_price())
