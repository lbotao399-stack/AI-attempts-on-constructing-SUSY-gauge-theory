from fractions import Fraction as F
from pathlib import Path
import hashlib,json
n=36
k=n//3
vf=n**4
vc=k**4
def eye(a): return [[F(i==j) for j in range(a)] for i in range(a)]
def tr(A): return [list(v) for v in zip(*A)]
def add(A,B,w=1): return [[x+w*y for x,y in zip(a,b)] for a,b in zip(A,B)]
def sc(A,w): return [[w*x for x in a] for a in A]
def mul(A,B): return [[sum(x*y for x,y in zip(a,b) if x and y) for b in tr(B)] for a in A]
def inv(A,det=False):
 r=len(A); M=[x+y for x,y in zip(A,eye(r))]; d=F(1)
 for j in range(r):
  p=next(i for i in range(j,r) if M[i][j])
  if p!=j: M[j],M[p]=M[p],M[j]; d=-d
  z=M[j][j]; d*=z; M[j]=[x/z for x in M[j]]
  for i in range(r):
   if i!=j and (z:=M[i][j]): M[i]=[x-z*y for x,y in zip(M[i],M[j])]
 return (d,[a[r:] for a in M]) if det else [a[r:] for a in M]
# On normalized spatial constants, original 81-entry average reduces to q=B/sqrt(3).
B=[[F(t//3==x) for t in range(n)] for x in range(k)]
assert mul(B,tr(B))==sc(eye(k),3)
J=sc(mul(tr(B),B),F(1,3))
assert mul(J,J)==J
T=[[F(0) for _ in range(n)] for _ in range(n)]
for t in range(n): T[t][(t+1)%n]=F(1 if t<n-1 else -1)
assert T[35][0]==-1
def plain(A): return [[str(x) for x in a] for a in A]
def digest(A): return hashlib.sha256(json.dumps(plain(A),separators=(',',':')).encode()).hexdigest()
def cross(G,fa,fb): return sum(fa[i]*G[i][j]*fb[j] for i in range(n) if fa[i] for j in range(n) if fb[j])
t=12
fd=[F(1,2) if j==t+1 else F(-1,2) if j==t-1 else F(0) for j in range(n)]
fp=eye(n)[12]
out=[]
for m in (F(-1,12*vf),F(0)):
 D=sc(eye(n),1+m)
 Dp=add(D,tr(T),-1); Dn=tr(Dp)
 # C=[[0,I],[-I,0]] and hence Dn=Dp^T yields C D skew.
 Lp=add(Dp,J)
 detLp,G=inv(Lp,True)
 assert detLp>0 and mul(Lp,G)==eye(n)
 assert mul(add(Dn,J),tr(G))==eye(n)
 BG=mul(B,G)
 H=add(sc(eye(k),3),mul(BG,tr(B)),-1)
 assert H==tr(add(sc(eye(k),3),mul(mul(B,tr(G)),tr(B)),-1))
 W=inv(Dp); HD=inv(H)
 # Exact source/contact recovery. sqrt(3)*G*q^T = G*B^T and the contact is not dropped.
 mean=mul(G,tr(B))
 connected=mul(mul(mean,HD),BG)
 assert W==add(G,connected)
 cont=cross(G,fd,fp); exch=cross(connected,fd,fp); total=cross(W,fd,fp)
 assert cont!=0 and exch!=0 and cont+exch==total
 # Native t=12 support is fine times 11 and 13 -> TWO neighboring cells, not a coarse ±1 stencil.
 assert [i//3 for i,x in enumerate(fd) if x]==[3,4]
 out.append(dict(bare_mass=str(m),lifts_floor=str(F(1,1296)+m),fine_L_plus_det=str(detLp),
                 D_coarse_plus_sha256=digest(H),G_plus_sha256=digest(G),
                 source_mean_plus_sha256=digest(mean),cross_contact=str(cont),exchange=str(exch),
                 directly_unblocked_source_pair=str(total)))

p,q=out
assert p['bare_mass']=='-1/20155392'
assert q['bare_mass']=='0'
assert [F(q[k]) for k in ('cross_contact','exchange','directly_unblocked_source_pair')]==[F(1,6),F(1,3),F(1,2)]
assert F(p['cross_contact'])!=0
print('PASS N=36 native AP Schur/contact/exchange exact: 1/6 + 1/3 = 1/2; nonzero mass contact retained')
