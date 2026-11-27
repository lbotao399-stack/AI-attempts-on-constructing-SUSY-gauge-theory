from fractions import Fraction as Q
from math import factorial,comb,nextafter,inf
import sys
import struct,json
modes=[(l,i,j) for l in (0,1,2,3) for i in range(17-l) for j in range(17-l)]
N=len(modes)
sr=list(struct.iter_unpack("<dddd",open("native48_ladder_far_schur_l03_defect12.bin","rb").read()))
assert len(sr)==(N-1)**2
def up(x):return nextafter(x,inf)
def A(a):return max(abs(x) for x in a)
schur=True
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
roots=[Q(1),Q(7,4),Q(9,4),Q(8,3)]
assert all(roots[l]**2>=2*l+1 for l in range(4))
L=[up(float(roots[l])) for l,i,j in modes]
Q0=[];Qk=[]
for l,i,j in modes:
 t=roots[l]
 Q0.append(up(float(t*cap(l,i,0)*cap(l,j,0)/(1-eps)**2)))
 Qk.append(up(float(t*(cap(l,i,0)*cap(l,j,1)+cap(l,i,1)*cap(l,j,0))/(1-eps)**2)))
sv=skv=se=sek=maxE=0.
for i in range(1,N):
 for j in range(1,N):
  k=sr[(i-1)*(N-1)+(j-1)]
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
print(json.dumps(dict(scope='full 966 far N16 projection, paired 00 pivot rank1 defect; all actual near endpoints remain untouched',
 n=N,max_normalized_far_defect_value=maxE,entry_abs_far_defect_sum=se,entry_abs_far_defect_k_sum=sek,
 normalized_near_contracted_residual_absolute_raw_jets=[sv,s2,ks,m],
 note='units far A00 at k1 times actual near scalar P00 at k1, not log score',
 paired_Schur_join=schur,maximum_R_cap=max(Q0),maximum_R_k_cap=max(Qk),pivots_exact_zero=True),indent=2))
