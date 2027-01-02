from itertools import product
from random import Random
# A literal two adjacent raw blocks in four dimensions, side 2L=6.
# Canonical tree per block rooted at its odd center representative.
L=3;S=2*L
dims=(2*S,S,S,S)
sites=list(product(*(range(n) for n in dims)))
def step(x,i,s):return tuple(a+s*(j==i) for j,a in enumerate(x))
def cell(x):return tuple(a//S for a in x)
def root(x):return tuple(c*S+S//2-1 for c in cell(x))
def route(x,y):
    out=[]
    for i in range(4):
        while x[i]!=y[i]:
            s=1 if y[i]>x[i] else -1
            nx=step(x,i,s);out.append((x,i,s));x=nx
    assert x==y
    return out
def stored(x,i,s):return (x if s>0 else step(x,i,-1),i)
edges=[(x,i) for x in sites for i in range(4) if x[i]+1<dims[i]]
tree=set()
for x in sites:
    u=root(x)
    if x==u:continue
    i=next(i for i in range(4) if x[i]!=u[i]);s=1 if u[i]>x[i] else -1
    tree.add(stored(x,i,s))
rand=Random(99);A={e:(0 if e in tree else rand.randrange(-7,8)) for e in edges}
def pathval(A,p):return sum(s*A[stored(x,i,s)] for x,i,s in p)
def rev(p):return [(step(x,i,s),i,-s) for x,i,s in reversed(p)]
# All actual tree path sums vanish for this deterministic permitted tree.
def tpath(x):
    y=x;p=[];r=root(x)
    while y!=r:
        i=next(i for i in range(4) if y[i]!=r[i]);s=1 if r[i]>y[i] else -1
        p.append((y,i,s));y=step(y,i,s)
    return rev(p)
def curl(A,x,i,j):return A[(x,i)]+A[(step(x,i,1),j)]-A[(step(x,j,1),i)]-A[(x,j)]
# Canonical global rectangle potential: B=A-du has each edge equal
# a canonical closed-loop circulation. This is the elementary additive
# local gauge decomposition used in the proof.
base=(0,0,0,0)
u={x:pathval(A,route(base,x)) for x in sites}
B={e:A[e]-(u[step(e[0],e[1],1)]-u[e[0]]) for e in edges}
n=0
for x,i in edges:
    y=step(x,i,1)
    assert pathval(A,tpath(x))==0 and pathval(A,tpath(y))==0
    p=tpath(x)+[(x,i,1)]+rev(tpath(y))
    q=route(root(x),root(y))
    assert pathval(A,p)==A[(x,i)]
    assert pathval(A,p)-pathval(A,q)==pathval(B,p)-pathval(B,q)
    e=(x,i)
    assert B[e]==pathval(A,route(base,x)+[(x,i,1)]+rev(route(base,y)))
    n+=1
for x in sites:
 for i in range(4):
  for j in range(i+1,4):
   if x[i]+1<dims[i] and x[j]+1<dims[j]:
    assert curl(A,x,i,j)==curl(B,x,i,j)
    n+=1
print(f'PASS {n} exact four-dimensional tree/root-route and additive gauge identities')
