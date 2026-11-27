from fractions import Fraction as F
from itertools import product
from os import environ
from fractions import Fraction as F
u=F(environ.get("B08_U","0"))
from iv import I, coord
def qc(s):return coord(s)
REVERSE=environ.get("B08_REFLECTED")=="yes"
N=36
zero=(F(1),F(0));q=(F(0),F(1))
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def inv(a):return (a[0],-a[1])
H=(35,1,0,0); E=(12,0,0,0)
def base(x,j):
 t,x,*p=(v%N for v in x)
 if j==0 and x==1 and p==[0,0] and t in (24,35):return q
 if j==1 and x in (34,35,0,1,2) and p==[0,0]:
  if t==11:return qc(u)
  if t==12:return q
  if t==13:return qc(1-u)
 return zero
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
arms={}
def reset(a,b):
 global u
 u=I(a,b)
 for t in (11,12,13):
  arms[t]={x:r for x in product(range(-4,5),range(-2,3),range(-2,3)) if (r:=clique((t,*x)))}
reset(u,u)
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
