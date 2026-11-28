from e07_kl_wide_x_macro_q8_reverse_sparse import *
from fractions import Fraction as F
from functools import lru_cache
import itertools,json
iv.dps=50
a=iv.sqrt(3)/2;b=iv.mpf(1)/2
cos=[1,a,b,0,-b,-a,-1,-a,-b,0,b,a]
sin=[cos[(3-i)%12] for i in range(12)]
mom=[]
for jj in itertools.product(range(6),repeat=4):
 k=[2*j+int(s==0)for s,j in enumerate(jj)]
 w=4-sum(cos[l]for l in k);d=iv.mpf(w*w+sum(sin[l]**2 for l in k))
 assert d.a>=iv.mpf('.25')
 mom.append((tuple(k),1/d))
Q2=((0,0,0,2),0)
P=[s for v in (x,Q,q,Q2)for s in (v[0],nbr(*v))]
Pp=[p[0],nbr(*p)]
@lru_cache(None)
def gram(a):
 return sum(cos[sum(k*y for k,y in zip(kk,a))%12]*d for kk,d in mom)/1296
def row_bound(P):
 return max(sum(abs(gram(tuple(b-a for a,b in zip(x,y)))) for y in P).b for x in P)
s=row_bound(P);pp=row_bound(Pp);oo=row_bound([orig])
D=json.loads(Path('e07_kl_wide_x_directed_fourier.json').read_text())['values']
def th(a,b):
 i=0
 for s,t in zip(a,b):i=6*i+(t-s)%6
 return sum(abs(read(v))for v in D[i])
def cross(A,B):
 return iv.sqrt(max(sum(th(a,b)for b in B).b for a in A)*max(sum(th(b,a)for a in A).b for b in B)).b
pS=cross(Pp,P);oS=cross([orig],P);pLocal=max(sum(th(a,b)for b in Pp).b for a in Pp)
print('actual free root gram and cross strong p, o and p-local',oo,pS,oS,pLocal)
assert s<iv.mpf('.30') and pp<iv.mpf('.12')
# Actual source sparse support, not a fictional current proxy. x,r each
# appears at most once in clover word, and never together; temporal r
# transporter absent (spatial link), Q/p/q have no observed C incidence.
for y in active:
 for u in (y,nbr(y,0)):
  for _,_,ww in ls[u]:
   tags=[a for a,_ in ww]
   assert tags.count(x)<=1 and tags.count(r)<=1
   assert not (x in tags and r in tags)
   assert all(e not in tags for e in (p,q,Q))
U={e:I for e in eds}
C0=Src(U)
assert all(abs(z).b==0 for z in C0.values())
def vec(e):
 out=[]
 for j in range(4):
  d=Src(U|{e:tuple(int(i==j)for i in range(4))})
  if j==0:assert all(abs(z).b==0 for z in d.values())
  else:out.append(d)
 return out
Cx=vec(x);Cr=vec(r)
def CGram(v):
 return [[sum(a.real*a2.real+a.imag*a2.imag for q,a in c.items() if (a2:=d.get(q,0)))for d in v]for c in v]
# Use real part of Hermitian Gram, sufficient for real quaternion
# coefficients in all source fields. Gershgorin valid with signed rows.
def n2(v):
 m=CGram(v)
 return max(sum(abs(z)for z in w).b for w in m)
cx=n2(Cx);cr=n2(Cr)
# Actual root B proportional to sin(theta_p). Verify its unique
# p fundamental read, no other source read, and exact unit coefficient.
root=[(pl,ww)for _,pl,ww in ls[orig]if pl in PLANES[3:]]
assert len(root)==1 and root[0][1]==[(p,-1)] or len(root)==1 and root[0][1]==[(p,1)]
B=root_source(U|{p:(0,1,0,0)})
bn=sum(abs(z)**2 for y in B for z in y)
assert bn.b<iv.mpf('1.000000000001') and bn.a<=1<=bn.b
Q2p=[Q2[0],nbr(*Q2)]
S=[j for v in (x,Q,q)for j in (v[0],nbr(*v))]
weak=[j for v in (p,r)for j in (v[0],nbr(*v))]
X2={"self":cross(Q2p,Q2p),"cross_strong":cross(Q2p,S),"cross_weak":cross(Q2p,weak),"weak_to_strong":cross(weak,S)}
print('real q2 block norms',X2)
print('actual strong q,x,Q free conditioned norm',cross(P,P));print('actual m0 strong free port gram norm',s,'p port',pp,'source Cx,Cr square norms',cx,cr,'B coefficient square',bn)
Path('e07_kl_wide_x_macro_q8_global_paired_quiet_constants.json').write_text(json.dumps(dict(q2_blocks={k:v._mpi_ for k,v in X2.items()},strong_free_K=cross(P,P)._mpi_,strong_free_G_P_sq=s._mpi_,p_free_G_P_sq=pp._mpi_,root_free_G_P_sq=oo._mpi_,p_to_strong=pS._mpi_,root_to_strong=oS._mpi_,p_local=pLocal._mpi_,C_x_sq=cx._mpi_,C_r_sq=cr._mpi_,B_p_unit_sq=bn._mpi_),indent=2)+'\n')
