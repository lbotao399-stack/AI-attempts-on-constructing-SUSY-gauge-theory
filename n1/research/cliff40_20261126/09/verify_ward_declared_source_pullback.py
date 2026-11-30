"""Exact finite source-map and dense shared-tag ideal fixtures; not lattice simulation."""
from random import Random
from fractions import Fraction as F
rng=Random(143208)

def add(a,b):
    c=a.copy()
    for k,v in b.items():c[k]=c.get(k,F(0))+v
    return {k:v for k,v in c.items() if v}
def scale(a,s):return {k:s*v for k,v in a.items() if s*v}
def mul(a,b):
    c={}
    for i,v in a.items():
      for j,w in b.items():
        if i&j:continue
        s=(-1)**sum((j&((1<<k)-1)).bit_count() for k in range(i.bit_length()) if i>>k&1)
        c[i|j]=c.get(i|j,F(0))+s*v*w
    return {k:v for k,v in c.items() if v}
def esum(ls):
    p={}
    for a in ls:p=add(p,a)
    return p
def norm(a,r):
    tot=F(0)
    for i,v in a.items():
        w=F(1)
        for k in range(len(r)):
            if i>>k&1:w*=r[k]
        tot+=abs(v)*w
    return tot
def submap(a,rows):
    out={}
    for i,v in a.items():
        p={0:v}
        for k,r in enumerate(rows):
            if i>>k&1:p=mul(p,r)
        out=add(out,p)
    return out
def rc():return F(rng.randrange(-4,5),rng.randrange(1,6))
maps=0;collisions=0
for _ in range(100):
    n,m=7,4
    rho=[F(rng.randrange(1,8),7) for j in range(m)]
    g=F(rng.randrange(1,8),9)
    rows=[{1<<j:g*rc() for j in range(m)}for i in range(n)]
    # Three genuinely distinct site labels map to the same original θ.
    for i in (0,1,2):rows[i]={1: g}
    r=[norm(x,rho)+F(rng.randrange(3),9)for x in rows]
    f={i:rc()for i in range(1<<n)if i.bit_count()%2==0}
    assert norm(submap(f,rows),rho)<=norm(f,r)
    assert submap({3:F(1)},rows)=={}
    assert submap({7:F(1)},rows)=={}
    maps+=1;collisions+=2
# Dense arbitrary field endpoint count with the same finite shared source set.
def mm(A,B):
    return [[esum(mul(A[i][k],B[k][j])for k in range(len(B)))for j in range(len(B[0]))]for i in range(len(A))]
def ma(A,B):return [[add(a,b)for a,b in zip(ar,br)]for ar,br in zip(A,B)]
def ms(A,s):return [[scale(a,s)for a in ar]for ar in A]
def ct(v):return {0:v}if v else {}
dense=0
for n in (4,6,8):
  m=4
  for _ in range(12):
    # U field endpoints × scalar slots, odd entries all use shared θ.
    U=[[{1<<h:rc()for h in range(m)}for j in range(3)]for i in range(n)]
    C=[[ct(F(i==j)+F(1,3))for j in range(3)]for i in range(3)]
    Ut=list(map(list,zip(*U)))
    D=mm(mm(U,C),Ut)
    assert all(add(D[i][j],D[j][i])=={}for i in range(n)for j in range(n))
    # Generic body inverse with actual skew parity, purely auxiliary.
    G=[[{} for j in range(n)]for i in range(n)]
    for i in range(0,n,2):
        G[i][i+1]=ct(F(1));G[i+1][i]=ct(F(-1))
    X=mm(G,D)
    I=[[ct(F(i==j))for j in range(n)]for i in range(n)]
    P=I;J=I
    for k in range(1,m//2+1):
        P=ms(mm(P,X),-1);J=ma(J,P)
    assert mm(P,X)==[[{}for j in range(n)]for i in range(n)]
    assert mm(ma(I,X),J)==mm(J,ma(I,X))==I
    dense+=1
gates=0
for _ in range(300):
    g=F(rng.randrange(1,9),9);β=4/(g*g)
    rho=F(rng.randrange(1,9),7);E=F(rng.randrange(1,6),4)
    c=β/F(8)/(E+1)/rho**2*F(rng.randrange(11),10)
    assert 8*c*(E+1)*rho**2<=β and c*(g*rho)**2<=1/(2*(E+1))
    gates+=1
print("PASS",maps,"weighted odd pullbacks;",collisions,"shared-tag collision controls;",dense,"dense shared-tag matrix inverses;",gates,"exact physical g gate controls")
