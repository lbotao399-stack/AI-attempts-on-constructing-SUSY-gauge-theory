from fractions import Fraction as F
from pathlib import Path
import hashlib,json
src={'fine.md':'0d0dbab28640198e25a0c88f170f1231afd731d625da465b04310dae36ee9756',
'block.md':'c59fe23cdfb0d054e952ed1a1dc447b1242fb057580f432ad06dd1033822d3b2',
'body.md':'d865ad79af2fd359d8fe4621b4fe99e89262aafb7c83153647bf13de27acc8f8',
'ward.md':'9c63317279d75f739fbdd8c7ade92a0da6f30ab1b3fe16a0d9f10f2d4573cbd9'}
for p,h in src.items():
 assert hashlib.sha256(Path(__file__).with_name(p).read_bytes()).hexdigest()==h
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
assert out[0]['D_coarse_plus_sha256']!=out[1]['D_coarse_plus_sha256']
print(json.dumps(dict(sources=src,scope='actual U=I native AP spatial-constant one color charge pair; F stencil unit source check, original chi/T/S vanish, no interacting marks',roster=out,
 fine_sites=vf,coarse_sites=vc,fine_dim=12*vf,coarse_dim=12*vc,positive_bonds=4*vf,
 direct_disintegration_free_links=320*vc,first_lift_pf_exponents=[6*vc,6*vf],
 stripe_changed_links=vc//2,stripe_price_over_h2=vc//4,
 single_fine_real64_vector_bytes=8*12*vf),indent=2))
