"""Actual native 48->16 nonflat StepData branches, original local gauge-orbit series."""
from fractions import Fraction as Q
from collections import defaultdict
import json
import native48_pilot as N
R=(1,4,10,16,19,16,10,4,1)
assert sum(R)==81 and sum(k*(-1)**j for j,k in enumerate(R))==1
def sign(x):return -1 if x%48 in (11,12,13) else 1
def qbranch(c):
 m=sum(Q(R[j],81)*sign(3*c+j-4) for j in range(9))
 k=sum(Q(R[j],81)*(1 if sign(3*c+j-4)==sign(3*c+3+j-4) else Q(1,81)) for j in range(9))
 qb=(1 if m>0 else -1) if abs(m)>Q(1,2) else sign(3*c)
 qa=1 # k>0 means best +I; fallback center uses q_b exponent y_b=0.
 assert k>0 and qb==(-1 if c==4 else 1)
 return qb,m,k
assert [qbranch(c)[0] for c in range(16)].count(-1)==1
def qsign(x,d,a,b):return qbranch(x[a])[0] if d==b else 1
def plane(a,b):
 H=[]
 for row in N.R:
  X=defaultdict(int)
  for e,k in row.items():
   x,d=e[:4],e[4]
   for u,v in N.G.planes:
    if d==u:X[x,u,v]+=k;X[tuple(t%16 for t in N.shift(x,v,-1)),u,v]-=k
    if d==v:X[tuple(t%16 for t in N.shift(x,u,-1)),u,v]+=k;X[x,u,v]-=k
  S=Q()
  for (x,u,v),f in X.items():
   y=tuple(t%16 for t in N.shift(x,u,1));z=tuple(t%16 for t in N.shift(x,v,1))
   sig=qsign(x,u,a,b)*qsign(y,v,a,b)*qsign(z,u,a,b)*qsign(x,v,a,b)
   assert sig==(-1 if (u,v)==(a,b) and x[a] in (3,4) else 1)
   S+=sig*f*f
  H.append(S)
  assert S.denominator==1
 led=sum(x*y for x,y in zip(N.w,H))/512
 return dict(stripe=[a,b],raw_row_signed_flux_squares=list(map(str,H)),lead_k4=str(led),
   log_noise_slope_sign=1 if led>0 else -1 if led<0 else 0)
def main():
 a,b=plane(0,1),plane(1,2)
 M=4*16**4;r=Q(1,8*M);k=Q(1,10**22)
 L=sum(map(abs,N.w));assert L<21
 assert k/r<Q(1,2)
 e=14*L*k**2/r**6
 for x in (a,b):
  z=Q(x['lead_k4']);assert z and e<abs(4*z)
  x['log_noise_slope_div_k4_box']=list(map(str,(4*z-e,4*z+e)))
 print(json.dumps(dict(scope='full site gauge orbit of two constructed nonflat first-body admissible inputs only',
  inputs=[a,b],k_certified_small=['0','1/10000000000000000000000'],site_orbit_method='independent SU2 Haar; exact fourth-degree trace moment and rigorous high-order remainder',
  actual_native_branch_all_16_groups=[[c,*map(str,qbranch(c))] for c in range(16)],
  whole_original_fine_measure=False),indent=2))
if __name__=='__main__':main()
