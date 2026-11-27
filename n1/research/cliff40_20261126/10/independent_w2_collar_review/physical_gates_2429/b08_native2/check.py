from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from itertools import product,combinations
from math import factorial, comb
import json
p=Path(__file__).parent
pins={'current.md':'4b5a941cc7548e8b244b2679e7d980d17f0ef4074dd65ede4ad51128a52b771e',
'boundary.md':'4c9edde331c89a889dc235e0963b2a290614afae04bac08ee0ce5c687c359a0b',
'mfree.json':'dbf7d06c5cb124d34f1c7f5e9b5367c449f2c28961866ea854c3478536fad191'}
for f,h in pins.items():assert sha256((p/f).read_bytes()).hexdigest()==h
n=2; sites=list(product(range(n),repeat=3));vs=len(sites)
I=(1,0,0,0);q=(0,1,0,0);r=(0,0,1,0)
def qi(x):return (x[0],-x[1],-x[2],-x[3])
def mul(x,y):
 a,b,c,d=x;e,f,g,h=y
 return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def Q(x,k):return q if k==0 and x[1] else r if k==1 and x[0] else I
def sh(x,j): y=list(x);y[j]^=1;return tuple(y)
def native_path(x,dirs):
 y=x; z=I; support=[]
 for d,s in dirs:
  if s<0:y=sh(y,d)
  a=Q(y,d);a=a if s>0 else qi(a)
  support.append((y,d));z=mul(z,a)
  if s>0:y=sh(y,d)
 assert x==y
 return z,frozenset(support)
def leaves(a,b):
 return [[(a,1),(b,1),(a,-1),(b,-1)],
    [(b,1),(a,-1),(b,-1),(a,1)],[(a,-1),(b,-1),(a,1),(b,1)],
    [(b,-1),(a,1),(b,1),(a,-1)]]
origin=(0,0,0)
support=[native_path(x,leaf)[1] for x in sites for a,b in combinations(range(3),2) for leaf in leaves(a,b)]
assert all(len(a)==4 for a in support)
assert len({native_path(origin,leaf)[1] for a,b in combinations(range(3),2) for leaf in leaves(a,b)})==12
clov=tuple(F(sum(native_path(origin,leaf)[0][k] for leaf in leaves(0,1)),2) for k in (1,2,3))
assert clov==(0,0,2)
Sg=sum(1-native_path(x,leaves(a,b)[0])[0][0] for x in sites for a,b in combinations(range(3),2))
# At this true field all Ti=Ti† on N2 (the outgoing pair of links along
# each direction is identical and each adjoint quaternion is symmetric).
assert all(Q(x,d)==Q(sh(x,d),d) for x in sites for d in range(3))
def diag_adj(u,c):
 e=tuple(int(j==c+1) for j in range(4))
 a=mul(mul(u,e),qi(u))
 assert a in (e,tuple(-b for b in e))
 return a[c+1]
def det_inv00(A):
 N=len(A);z=[list(map(F,row))+[F(j==0)] for j,row in enumerate(A)]; det=F(1)
 for j in range(N):
  k=next(k for k in range(j,N) if z[k][j])
  if k!=j:z[k],z[j]=z[j],z[k];det=-det
  a=z[j][j];det*=a;z[j]=[v/a for v in z[j]]
  for i in range(N):
   if i!=j:
    a=z[i][j];z[i]=[v-a*w for v,w in zip(z[i],z[j])]
 return det,z[0][-1]
vals=[]
for m in (F(-1,2592),F(0)):
 ld=[]
 for c in range(3):
  A=[[F(4+m) if i==j else F(0) for j in range(vs)] for i in range(vs)]
  for i,x in enumerate(sites):
   for d in range(3):A[i][sites.index(sh(x,d))]-=diag_adj(Q(x,d),c)
  assert all(A[i][j]==A[j][i] for i in range(vs) for j in range(vs))
  ld.append(det_inv00(A))
 bdet=(ld[0][0]*ld[1][0]*ld[2][0])**2
 Fint=bdet*4*ld[2][1] # exact Acan=0 one-particle Fock boundary integrand
 vals.append(dict(m=str(m),B_48_det=str(bdet),Fock_v_contraction=str(Fint),Fock_v_contraction_approx=float(Fint)))
assert vals[1]['Fock_v_contraction']=='345560294648870474301450000'
# 4 nonduplicated Haar-orthogonal leaves, native vector coefficient per leaf v/2.
leaf=F(3,16); norm=4*leaf
assert norm==F(3,4) and 3*vs*norm==18
# Irrep multiplier ratio lambda_l/lambda_0=I_{l+1}(4)/I_1(4).
def bess(order,k):
 term=F(2**order,factorial(order));v=term
 for j in range(1,k+1):
  term*=F(4,j*(j+order));v+=term
 rr=F(4,(k+1)*(k+1+order))
 return v,v+term*rr/(1-rr)
b1=bess(1,20);b2=bess(2,20)
l,h=b2[0]/b1[1],b2[1]/b1[0]
# Degree-64 cutoff scalar polynomial expanded in z=L+R; known growth factor.
T0=[F(1)]; T1=[F(1),F(-1)]
for _ in range(2,65):
 T2=[F(0)]*(len(T1)+1)
 for j,a in enumerate(T1):T2[j]+=2*a;T2[j+1]-=2*a
 for j,a in enumerate(T0):T2[j]-=a
 T0,T1=T1,T2
eta=F(1,8);den=sum(a*(-eta)**j for j,a in enumerate(T1))
pol=[-a/den for a in T1];pol[0]+=1
qq=[F(0)]*64
for j in range(64,0,-1):
 qq[j-1]=pol[j]
 pol[j-1]-=eta*qq[j-1]
assert pol[0]==0
l1=sum(abs(a)*2**j for j,a in enumerate(qq))
sq=4*l1*l1
assert sq>10**69
qh=[sum(qq[j]*qq[i-j] for j in range(max(0,i-63),min(i,63)+1)) for i in range(127)]
def cv(n,k): return comb(n,k) if 0<=k<=n else 0
Q2={}
for j,c in enumerate(qh):
 for i in range(j+3):
  Q2[i,j+2-i]=c*(cv(j,i-2)-2*cv(j,i-1)+cv(j,i))
def coefficient_norm(base):
 rr={}
 for i,j in Q2:
  for a,b,c in base:
   rr[i+a,j+b]=rr.get((i+a,j+b),F(0))+Q2[i,j]*c
 return sum(abs(v) for v in rr.values()),sum(v!=0 for v in rr.values())
normE,nE=coefficient_norm([(22,10,F(1,2)),(10,22,F(1,2))])
normF,nF=coefficient_norm([(23,9,F(1,4)),(21,11,F(-1,4)),(11,21,F(-1,4)),(9,23,F(1,4))])
assert normE>10**67 and normF>10**66
print(json.dumps(dict(scope='true spatial N2 original projected magnetic canonical source and one native Fock integrand; no full Haar T moment or physical B08 ratio',
 pins=pins,site_count=vs,positive_spatial_bonds=24,clover01_native=list(map(str,clov)),spatial_action_deficit=Sg,
 exact_Acan_zero_at_this_field=True,one_particle_fock_integrand_fixtures=vals,
 exact_Haar_kinetic_source_norm_squared=str(norm),
 full_magnetic_one_spin_spatial_sum_norm_squared=str(3*vs*norm),
 relative_local_kinetic_norm_bounds=[str(norm*l**4),str(norm*h**4)],relative_local_kinetic_norm_display=float(norm*l**4),
 kinematic_dimension_ceiling_L1=2**48*5**24,
 naive_cheb_Q_squared_word_l1_upper=float(sq),naive_E_q_word_l1_exact_float=float(normE),naive_F_q_word_l1_exact_float=float(normF),actual_scalar_word_counts_E_q_F_q=[nE,nF],cheb_max_true_temporal_period=164,
 conservative_distinct_trace_words_per_component=12513),indent=2))
