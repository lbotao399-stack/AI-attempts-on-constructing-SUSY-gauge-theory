from fractions import Fraction as Q
from math import factorial,comb,nextafter,inf
import sys
import struct,json
modes=[(l,i,j) for l in (0,1) for i in range(17-l) for j in range(17-l)]
N=len(modes)
raw=list(struct.iter_unpack('<dddd',open('native48_ladder_far_power12.bin','rb').read()))
assert len(raw)==N*N
def up(x):return nextafter(x,inf)
def dn(x):return nextafter(x,-inf)
def U(a,b):return dn(a[0]+b[0]),up(a[1]+b[1])
def S(a,b):return dn(a[0]-b[1]),up(a[1]-b[0])
def M(a,b):
 z=[u*v for u in a for v in b];return dn(min(z)),up(max(z))
def D(a,b):
 assert b[0]>0
 return M(a,(dn(1/b[1]),up(1/b[0])))
def A(a):return max(abs(x) for x in a)
schur="--schur" in sys.argv
z=raw[0][:2];g=D(raw[0][2:],z)
if schur:
 sr=list(struct.iter_unpack("<dddd",open("native48_ladder_far_schur_defect12.bin","rb").read()))
 assert len(sr)==(N-1)**2
V=[D(v[:2],z) for v in raw];W=[D(v[2:],z) for v in raw]
def cap(l,m,nk):
 s=Q()
 for n in range(17):
  H=Q(comb(2*n+2,n+1),4**n*factorial(n)*factorial(n+2))
  for p in range(l,n+1,2):
   r=(m-n+p)
   if r<0 or r%2 or r//2>(p-l)//2:continue
   c=14**(n-p)*2**p*comb(n,p)*comb((p-l)//2,r//2)
   s+=H*Q(c,p+l+1)*((16+2*n) if nk else 1)
 return s
eps=Q('3.138e-11')
L=[up(float(Q(7,4) if l else 1)) for l,i,j in modes]
Q0=[];Qk=[]
for l,i,j in modes:
 t=Q(7,4) if l else Q(1)
 Q0.append(up(float(t*cap(l,i,0)*cap(l,j,0)/(1-eps)**2)))
 Qk.append(up(float(t*(cap(l,i,0)*cap(l,j,1)+cap(l,i,1)*cap(l,j,0))/(1-eps)**2)))
sv=skv=se=sek=maxE=0.
for i in range(1,N):
 for j in range(1,N):
  e=i*N+j;u=i*N
  vk=M(V[u],V[j]);vv=S(V[e],vk)
  w=S(W[e],S(U(M(W[u],V[j]),M(V[u],W[j])),M(vk,g)))
  if schur:
   k=sr[(i-1)*(N-1)+(j-1)]
   assert k[0]<=vv[1] and k[1]>=vv[0] and k[2]<=w[1] and k[3]>=w[0]
   vv,w=k[:2],k[2:]
  a=A(vv);b=A(w)
  maxE=max(maxE,a)
  se=up(se+a);sek=up(sek+b)
  t=up(L[i]*Q0[j]);tt=up(L[i]*Qk[j])
  sv=up(sv+up(a*t));skv=up(skv+up(up(b*t)+up(a*tt)))
# raw k on 40 original near stars: a star ∂k F/F <=8 ->320.
# six source marks: raw phase-squared and derivative score from original positive auxiliaries.
# Raw s2 coefficient ≤21, mixed coefficient ≤(78+42*320)/2=6759.
s2=up(21*sv);ks=up(skv+up(320*sv));m=up(up(6759*sv)+up(21*skv))
print(json.dumps(dict(scope='full 545 far N16 projection, paired 00 pivot rank1 defect; all actual near endpoints remain untouched',
 n=N,max_normalized_far_defect_value=maxE,entry_abs_far_defect_sum=se,entry_abs_far_defect_k_sum=sek,
 normalized_near_contracted_residual_absolute_raw_jets=[sv,s2,ks,m],
 note='units far A00 at k1 times actual near scalar P00 at k1, not log score',
 paired_Schur_join=schur,maximum_R_cap=max(Q0),maximum_R_k_cap=max(Qk),pivots_exact_zero=True),indent=2))
