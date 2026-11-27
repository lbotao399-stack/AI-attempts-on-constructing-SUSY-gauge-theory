"""Native 48->16 exact local six-cycle correction and KP radius replay."""
from fractions import Fraction as Q
from collections import defaultdict
import sys,json
from pathlib import Path
import native48_pilot as N
import native48_nonflat as F
D=Path(__file__).parent
M=16
def nb(x,d,s):return tuple((z+(s if i==d else 0))%16 for i,z in enumerate(x))
def edge(x,y):
 for d in range(4):
  if nb(x,d,1)==y:return x+(d,),1
  if nb(y,d,1)==x:return y+(d,),-1
 raise ValueError()
def neighbors(x):
 return [nb(x,d,s) for d in range(4) for s in (1,-1)]
def cycles():
 # Canonical orientation via least marked edge; each true cycle counted once.
 for e in sorted(N.E):
  x,d=e[:4],e[4];y=nb(x,d,1)
  todo=[(x,y)]
  while todo:
   z=todo.pop()
   for u in neighbors(z[-1]):
    if u==x:
     if len(z)!=6:continue
     ed=[edge(z[k],z[(k+1)%6]) for k in range(6)]
     if e==min(q for q,s in ed if q in N.E):yield ed
    elif len(z)<6 and u not in z:
     # No need to explore if already crossed a smaller marked edge.
     q,s=edge(z[-1],u)
     if q in N.E and q<e:continue
     todo.append(z+(u,))
def main():
 a=[(0,1),(1,2)]
 raw=[[0]*21 for x in a]; n=0
 for cyc in cycles():
  n+=1
  idx=[(e,s) for e,s in cyc if e in N.E]
  flux=[sum(s*row.get(e,0) for e,s in idx)**2 for row in N.R]
  for j,(u,v) in enumerate(a):
   sig=(-1)**sum(e[4]==v and e[u]==4 for e,s in cyc)
   for k,x in enumerate(flux):raw[j][k]+=sig*x
 L=16*sum(abs(w)*len(row) for w,row in zip(N.w,N.R))
 rr=Q(1,800);t=576*rr; assert t**4/(1-t)<1
 kk=Q(5,10**8);assert 0<kk/rr<Q(1,32)
 # Tail n>=8; sum n q^n/q^8 <= 8/(1-q)+q/(1-q)^2 <=9.
 err=9*L*kk**4/rr**8
 out=[]
 for (i,j),R in zip(a,raw):
  c4=Q(F.plane(i,j)['lead_k4'])
  c6=sum(w*x for w,x in zip(N.w,R))/8192-c4/6
  tail=6*abs(c6)*kk**2+err; assert tail<abs(4*c4)
  out.append(dict(stripe=[i,j],fourth=str(c4),sixth=str(c6),sixth_signed_flux_squares=list(map(str,R)),
    normalized_slope_box=[str(4*c4-tail),str(4*c4+tail)]))
 print(json.dumps(dict(loops6_touching_original_probe_union=n,coefficients=out,analytic_k_radius=str(rr),
  actual_stripe_sign_certified_k_max=str(kk),local_coefficient_bound=str(L),whole_law=False),indent=2))
if __name__=='__main__':main()
