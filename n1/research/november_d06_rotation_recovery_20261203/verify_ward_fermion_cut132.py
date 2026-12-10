#!/usr/bin/env python3
"""R132 exact input pins, real AP adjoint Wilson source and finite coherent checks.

The microscopic algebra is exact. No simulation of a thermal continuum
limit, and no formalization of the analytic hard supplier.
"""
from pathlib import Path
from itertools import product
from random import Random
from fractions import Fraction as Q
import hashlib
import sympy as s

here=Path(__file__).resolve().parent
root=here.parent
pins={
 'r128_research/ward_vertex128.md':'6c1b1f213dc0521c8c80204fb595b68927b40798',
 'r129_research/ward_link_eom129.md':'3aa553bd9eeb47eeb166b3c7ba95a1879f79b658',
 'r129_research/ward_residual129.md':'e20bacc705c5302dfc4cd4165ab1fa3275c0736e',
 'r117_research/reverse117.md':'a48f29d6d76e4d931a4ffdf4d8e7053cc01b362a',
 'r117_research/flip117.md':'2f262908c32852321d5754cd941755124641bc73',
 'r117_research/sandwich117.md':'e91501096e72978cbbaed5c09857360d7c7a5d45',
 'r118_research/outer118.md':'4f90a30ac9fc5f071d2188bc190eb44a8f000add',
 'r118_research/outer_review118.md':'cddc1c857105733fa7ca7a11df1c02a649d510e0',
 'r118_research/literal_tail118.md':'1d9ccb18d5b4af6cdc54680daa4935c7cf584c08',
 'r130_research/reverse_gate130.md':'bb4e1890ae2722e526f450ccc87bf512fe5fa3f3',
 'r131_research/ward_bfermion_current131.md':'60b40158c920e289c5cba45b8865047b4947e3a6',
 'r131_research/ward_bfermion_current_review131.md':'9bab28bc0fe49ce982a699bc2bcce080b0b318d1',
 'r130_research/ward_middle130.md':'b6ca08c85fc6c1f1f176ff1a3c1942412d842b9f',
 'r126_research/clock126.md':'aad9083e3743290b66cdbf5f28c00be2fcf77dfd',
 'r117_research/compatible_mixed117.md':'9aff0a1897561658168b71f0e4b404e18952a2f1',
 'r128_leads/flat_replay/all_slab_majorana_transfer.md':'e43f6139774cd87ca54f764fa8f9705667c8726c',
 'r128_leads/flat_replay/source_transfer_theorem.md':'75324f1cb1179284b54652d2eb2dc8f16e2087a5',
 'r132_leads/historical/n1/research/overlap_adjoint_20261205/covariant_translation_stress_dec09.md':'c0622959cf28b586e86b71bf18abdea4ca146998',
}
for p,h in pins.items():
 name=Path(p).name
 candidates=[here/name,root/p]
 repo=here.parents[2]
 if name=='all_slab_majorana_transfer.md':
  candidates.append(repo/'n1/research/continuum_20261124/all_slab_majorana_transfer.md')
 elif name=='source_transfer_theorem.md':
  candidates.append(repo/'archive/dormant_routes/native_25_26/stage25_20261124/source_transfer_theorem.md')
 elif name=='covariant_translation_stress_dec09.md':
  candidates.extend([repo/'n1/research/overlap_adjoint_20261205/covariant_translation_stress_dec09.md',
                     repo.parents[0]/'historical/n1/research/overlap_adjoint_20261205/covariant_translation_stress_dec09.md'])
 matches=[]
 for file in candidates:
  if file.is_file():
   b=file.read_bytes()
   if hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h:matches.append(file)
 assert matches,(p,h,candidates)
print('verified authentic input pins:',len(pins))

rng=Random(132061)
R=s.Rational; I=s.I
def eq(a,b):
 d=s.SparseMatrix(a-b)
 return all(s.expand(v)==0 for v in d.todok().values())
def kron(a,b):return s.kronecker_product(s.SparseMatrix(a),s.SparseMatrix(b))
def mul(a,b):
 w,x,y,z=a;v,i,j,k=b
 return (w*v-x*i-y*j-z*k,w*i+x*v+y*k-z*j,w*j-x*k+y*v+z*i,w*k+x*j-y*i+z*v)
def iv(q):return(q[0],-q[1],-q[2],-q[3])
def adj(q):
 w,x,y,z=q
 return s.Matrix([[w*w+x*x-y*y-z*z,2*(x*y-w*z),2*(x*z+w*y)],
                   [2*(x*y+w*z),w*w-x*x+y*y-z*z,2*(y*z-w*x)],
                   [2*(x*z-w*y),2*(y*z+w*x),w*w-x*x-y*y+z*z]])
def ad(v):
 x,y,z=v
 return s.Matrix([[0,-2*z,2*y],[2*z,0,-2*x],[-2*y,2*x,0]])
pool=[(1,0,0,0),(R(1,2),)*4]+[tuple(R(3,5) if j==0 else R(4*sg,5) if j==i else 0 for j in range(4)) for i in (1,2,3) for sg in(-1,1)]
N=4; sites=list(product(range(N),repeat=2)); inds={x:i for i,x in enumerate(sites)}; d=3*len(sites)
def step(x,a,sg=1):
 y=list(x);y[a]=(y[a]+sg)%N;return tuple(y)
def path(links,x,word):
 q=(1,0,0,0)
 for a,sg in word:
  if sg>0:q=mul(q,links[x,a]);x=step(x,a)
  else:x=step(x,a,-1);q=mul(q,iv(links[x,a]))
 return q
def shift(links,a):
 out={}
 for x in sites:
  y=step(x,a);U=adj(links[x,a])*(-1 if x[a]==N-1 else 1)
  for i,j in product(range(3),repeat=2):
   if U[i,j]:out[3*inds[x]+i,3*inds[y]+j]=U[i,j]
 return s.SparseMatrix(d,d,out)
def diagblock(f):
 return s.SparseMatrix(s.diag(*[f(x) for x in sites]))
def slice_indices(t,spin=4):return [a*d+3*inds[t,x]+k for a in range(spin) for x in range(N) for k in range(3)]
def sub0(M,t):ids=slice_indices(t,1);return M.extract(ids,ids)

eps=s.Matrix([[0,1],[-1,0]])
paulis=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
zero=s.zeros(2); gt=s.diag(1,1,-1,-1)
gs=[s.BlockMatrix([[zero,I*p],[-I*p,zero]]).as_explicit() for p in paulis]
C4=s.BlockMatrix([[zero,eps],[eps,zero]]).as_explicit()
ID=s.eye(4*d); C=kron(C4,s.eye(d)); Gt=kron(gt,s.eye(d))
r=R(1,4);kap=r/2
nfield=nblocks=nsource=ngrad=0
for geom in (0,1,2):
 links={(x,a):(pool[0] if geom==0 and a==0 and x[0]<N-1 else rng.choice(pool)) for x in sites for a in (0,1)}
 t=shift(links,0); z=shift(links,1); Id=s.eye(d); nab=(t-t.T)/2; W=Id-(t+t.T)/2
 fp={x:path(links,x,((0,1),(1,1),(0,-1),(1,-1))) for x in sites}
 fm={x:path(links,x,((0,-1),(1,1),(0,1),(1,-1))) for x in sites}
 Aa=diagblock(lambda x:ad([(fp[x][j]-fm[x][j])/2 for j in (1,2,3)]))
 Bb=diagblock(lambda x:ad([(fp[x][j]+fm[x][j])/2 for j in (1,2,3)]))
 Eplus=diagblock(lambda x:adj(fp[x])-s.eye(3)-ad(fp[x][1:]))
 Eminus=diagblock(lambda x:adj(fm[x])-s.eye(3)-ad(fm[x][1:]))
 E=(Eplus*z*t-Eminus*z*t.T)/2
 Rem=Aa*z*W-Bb*z*nab-E
 assert eq(Rem,Aa*z-(nab*z-z*nab));nfield+=1
 Rev=-z.T*Rem*z.T
 assert eq(Rev,-z.T*Aa-(nab*z.T-z.T*nab));nfield+=1
 for Gsp4,pauli in zip(gs,paulis):
  Gsp=kron(Gsp4,s.eye(d));Pm=(ID-Gsp)/2;Pp=(ID+Gsp)/2
  Z=kron(s.eye(4),z); Nab=kron(s.eye(4),nab)
  Hsp=Pm*Z+Pp*Z.T; Ds=ID-r*Hsp
  Rfull=-(Pm*kron(s.eye(4),Rem)+Pp*kron(s.eye(4),Rev))
  DA=-(Pm*kron(s.eye(4),Aa*z)-Pp*kron(s.eye(4),z.T*Aa))
  Cross=Nab*Hsp-Hsp*Nab
  assert eq(Rfull, DA+Cross);nfield+=1
  assert eq(Cross,-(Nab*Ds-Ds*Nab)/r);nfield+=1
  assert eq(-C*Cross.T*C,Cross);nfield+=1
  assert eq((C*Cross).T,-C*Cross);nfield+=1
  if geom!=0:continue
  # Mark at one time, arbitrary profile to both endpoints, native AP spatial shift.
  sd=3*N; Eps=kron(eps,s.eye(sd)); It=s.eye(2*sd); zz=s.zeros(2*sd)
  conv=s.BlockMatrix([[zz,Eps],[It,zz]]).as_explicit(); Ch=kron(C4,s.eye(sd))
  for tick in (1,2):
   phid=[rng.randrange(-3,4) for _ in range(N)]
   f=s.diag(*[phid[x] if tt==tick else 0 for tt,x in sites for k in range(3)])
   F=kron(s.eye(4),f)
   Gcross=(F*Cross+Cross*F)/2
   # Test actual two chronological pairs and compare gradient residual to Hdagger reverse V.
   g=[phid[(x+1)%N]-phid[x] for x in range(N)]
   gf=s.diag(*[g[x] if tt==tick else 0 for tt,x in sites for k in range(3)])
   V=(z.T*gf-gf*z)/2; V4=kron(s.eye(4),V)
   Hdag=(ID-Gt)/2*kron(s.eye(4),t.T)+(ID+Gt)/2*kron(s.eye(4),t)
   Krev=(V4*Gt*Hdag+Gt*Hdag*V4)/4
   for u,v in ((tick-1,tick),(tick,tick+1)):
    Zu=sub0(z,u);Zv=sub0(z,v)
    Bu=kron(s.eye(2),s.eye(sd)-kap*(Zu+Zu.T));Bv=kron(s.eye(2),s.eye(sd)-kap*(Zv+Zv.T))
    Au=I*kap*kron(eps*pauli,Zu-Zu.T);Av=I*kap*kron(eps*pauli,Zv-Zv.T)
    fu=kron(s.eye(2),sub0(f,u));fv=kron(s.eye(2),sub0(f,v))
    Qu=fu*(Bv-Bu)+(Bv-Bu)*fv
    Aco=fu*(Av-Au)+(Av-Au)*fv
    Aac=fu*(Av.H-Au.H)+(Av.H-Au.H)*fv
    expect=s.BlockMatrix([[Aco,-Qu],[Qu,Aac]]).as_explicit()
    raw=(C*Gcross).extract(slice_indices(u),slice_indices(v))
    assert eq(conv.T*raw*conv,-expect/(4*r));nblocks+=1
    # B identities with actual spatial transports at each independent clock.
    ph=fu+fv; comm=Bu*fu-fu*Bu+Bv*fv-fv*Bv
    assert eq(Qu,ph*Bv-Bu*ph+comm);ngrad+=1
    Vsite=kron(s.eye(2),sub0(V,tick))
    assert eq(comm,r*Vsite);ngrad+=1
    # Outer source of native commutator leftover equals negative BOTH original V placements.
    native=(C*Krev).extract(slice_indices(u),slice_indices(v))
    nativeC=conv.T*native*conv
    assert eq(nativeC[:2*sd,2*sd:],-comm/(4*r));nsource+=1
    assert eq(nativeC[2*sd:,:],s.zeros(2*sd,4*sd));nsource+=1
print('actual compact AP path/charge/commutator:',nfield,
      '; chronological four coherent blocks:',nblocks,
      '; native profile gradients:',ngrad,
      '; exact reverse mixed placement/sign:',nsource)

# Exact one-Majorana Gaussian Fock coefficient checks at independent two-site
# B,A values (the preceding checks establish the actual Wilson spin/gauge coefficients).
def fock(n):
 d=1<<n
 c=[s.SparseMatrix(d,d,{(m^(1<<j),m):(-1)**((m&((1<<j)-1)).bit_count()) for m in range(d) if m>>j&1}) for j in range(n)]
 return c,[v.H for v in c]
c,cd=fock(2);Id=s.eye(4)
def exterior(M):
 G=s.zeros(4)
 for a,b in product(range(4),repeat=2):
  aa=[i for i in range(2) if a>>i&1];bb=[i for i in range(2) if b>>i&1]
  if len(aa)==len(bb):G[a,b]=M.extract(aa,bb).det() if aa else 1
 return G
def den(B,A):
 P=-sum((A[i,j]*c[i]*c[j] for i,j in product(range(2),repeat=2)),s.zeros(4))/(2*r)
 assert eq(P*P,s.zeros(4))
 L=Id+P
 return L*B.det()*exterior(r*B.inv())*L.H
def contract(a,M,b,K):
 return sum((M[i,j]*a[i]*K*b[j] for i,j in product(range(2),repeat=2)),s.zeros(4))
ncar=ncancel=0
for k in range(16):
 Bu=s.Matrix([[R(3,4)+R(k,101),R(1,17)],[R(1,17),R(7,8)]])
 Bv=s.Matrix([[R(5,6),R(1+k,91)],[R(1+k,91),R(4,5)]])
 Au=s.Matrix([[0,R(k+1,53)+I*R(1,31)],[-R(k+1,53)-I*R(1,31),0]])
 Av=s.Matrix([[0,R(2,29)-I*R(k+1,47)],[-R(2,29)+I*R(k+1,47),0]])
 Cu,Cv=den(Bu,Au),den(Bv,Av)
 cu=[Cu.inv()*x*Cu for x in c];cv=[Cv*x*Cv.inv() for x in cd]
 xu=[r*c[i]+sum((s.conjugate(Au[i,j])*cd[j] for j in range(2)),s.zeros(4)) for i in range(2)]
 zv=[r*cd[i]+sum((Av[i,j]*c[j] for j in range(2)),s.zeros(4)) for i in range(2)]
 for i in range(2):
  assert eq(sum((Bu[i,j]*cu[j] for j in range(2)),s.zeros(4)),xu[i]);ncar+=1
  assert eq(sum((Bv[i,j]*cv[j] for j in range(2)),s.zeros(4)),zv[i]);ncar+=1
 pu=s.diag(rng.randrange(-3,4),rng.randrange(-3,4));pv=s.diag(rng.randrange(-3,4),rng.randrange(-3,4))
 Ph=pu+pv;M=pu*(Bv-Bu)+(Bv-Bu)*pv
 cm=Bu*pu-pu*Bu+Bv*pv-pv*Bv
 assert eq(M,Ph*Bv-Bu*Ph+cm);ncancel+=1
 assert eq(Bu.inv()*M*Bv.inv(),Bu.inv()*Ph-Ph*Bv.inv()+Bu.inv()*cm*Bv.inv());ncancel+=1
 # Prove equal contraction retaining a completely noncommuting intervening word K.
 # At the genuine pointwise temporal cut K is a scalar times Fock identity;
 # the arbitrary separator is a stronger matrix coefficient guard, not thermal data.
 K=s.Matrix(4,4,[rng.randrange(-2,3) for z in range(16)])
 assert eq(contract(cu,M,cv,K),contract(cu,Ph,zv,K)-contract(xu,Ph,cv,K)+contract(cu,cm,cv,K));ncancel+=1
print('exact independent positive Gaussian raw CAR identities:',ncar,
      '; own-side inverse/chronological coefficient cancellation:',ncancel)

# Distinct raw link derivative orientations with noncommuting held densities.
mat=lambda n:s.Matrix(n,n,[rng.randrange(-3,4) for _ in range(n*n)])
ncontact=0
for i in range(32):
 Dx=kron(mat(2),s.eye(2));Dy=kron(s.eye(2),mat(2))
 W=mat(4);U=mat(4);K1=s.eye(4)+Dx-Dy;K2=s.eye(4)+Dx*Dy;K3=s.eye(4)+Dy+Dx
 assert eq(K1*(-W*Dx-Dx*W)*K2, -K1*W*K2*Dx-K1*Dx*W*K2);ncontact+=1
 assert eq(K1*(Dx*Dy*W+Dy*W*Dx+Dx*W*Dy+W*Dx*Dy)*K2,
           K1*(Dx*(Dy*W+W*Dy)+(Dy*W+W*Dy)*Dx)*K2);ncontact+=1
 FF=K1*W*K2*Dx*U*K3*Dy
 FP=K1*W*K2*Dx*Dy*U*K3
 PF=K1*Dx*W*K2*U*K3*Dy
 PP=K1*Dx*W*K2*Dy*U*K3
 assert eq(FF+FP+PF+PP,K1*(Dx*W+W*Dx)*K2*(Dy*U+U*Dy)*K3);ncontact+=1
for W,t in product([Q(i,30) for i in range(31)],repeat=2):
 assert W**2*(W**3+W*t)<=2*W**3
print('raw A-sum same/adjacent-center chronology:',ncontact,'; external W^2 budget guards: 961')
