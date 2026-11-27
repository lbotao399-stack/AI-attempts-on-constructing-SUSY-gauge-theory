"""Original N6 one-link conditional clipping/Pf arithmetic, no factors or runs."""
import json,re,sys
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product,combinations
from math import factorial,comb
sys.set_int_max_str_digits(20000)
PIN='dfcb2cca9c73c1c409ce9cdac886b61804da3e257b599b0c61edc6e2a55dfd0d'
N=6; S=range(N)
def step(x,k,d):
 y=list(x);y[k]=(y[k]+d)%N;return tuple(y)
def support(changes):
 """All changed links have parallel quaternion v (arbitrary rational multiples).
    If loops meet <=1 changed link the exponent is exact; geometry marks potential supports otherwise.
 """
 out={}
 for x in product(S,repeat=4):
  for i,j in combinations(range(4),2):
   path=((i,1),(j,1),(i,-1),(j,-1))
   counts=[0]*len(changes)
   for h in range(4):
    y=x
    for mu,d in path[h:]+path[:h]:
     a=y if d==1 else step(y,mu,-1)
     if (a,mu) in changes:counts[changes.index((a,mu))]+=d
     y=step(y,mu,d)
    assert y==x
   if any(counts):out[x,(i,j)]=tuple(counts)  # twice the clover vector's coefficients for a sole changed link
 return out
def need(x,msg):
 if not x:raise ValueError(msg)
def polynomial(line):
 st=line.split(' + ');out={}
 for u in st:
  r=re.fullmatch(r'(\d+)(\*u(?:\*\*(\d+))?)?(?:/(\d+))?',u)
  need(r is not None,'Pf polynomial format')
  a,term,k,d=r.groups();k=int(k or 1) if term else 0
  need(k not in out,'repeated coefficient');out[k]=Q(int(a),int(d or 1))
 need(set(out)=={0,1,2} and all(v>0 for v in out.values()) and sum(out.values())==1,'unexpected compressed Pf')
 return out
def mom(k):return Q(comb(2*k,k),(k+1)*4**k)
def enclosure(p,K=240):
 # Haar w=q0 has E w^(2k)=Catalan_k/4^k and odd moments zero.
 # Sum exact Taylor through K; uniform geometric upper on absolute remainder.
 kappa=48
 pw=[Q(kappa**k,factorial(k)) for k in range(K+2)]
 tail=pw[-1]/(1-Q(kappa,K+2))
 den=sum(pw[:K+1])
 n=sum(pw[k]*sum(a*mom(i+k//2) for i,a in p.items()) for k in range(0,K+1,2))
 return n/(den+tail),(n+tail)/den
def outward(x,N=15):
 z=10**N
 return [str(Q((x[0]*z).__floor__(),z)),str(Q((x[1]*z).__ceil__(),z))]
def main(path):
 raw=Path(path).read_bytes();need(sha256(raw).hexdigest()==PIN,'frozen exact N6 Pf result mismatch')
 data=[json.loads(l) for l in raw.splitlines()]
 need([r['mass'] for r in data]==['0','-222399981598543/18446744073709551616','-222399981598543/9223372036854775808'],'deployed masses mismatch')
 ans=[]
 for r in data:
  need(r['V']==1296 and r['native_axis']==1 and r['source_sites']==[0,36] and r['all_ratios_oriented_positive'],'wrong centered native pivot')
  p=polynomial(r['ratio_polynomial'])
  need(p[0]==Q(r['min_ratio_exact']) and p[0]>Q(88,100),'unproven positive Pf')
  z=enclosure(p)
  need(0<z[0]<z[1]<1 and z[1]-z[0]<Q('1e-70'),'bad conditional normalization')
  ans.append(dict(m=r['mass'],conditional_oriented_Z_over_free_Pf=outward(z),D=['0','0'],B='UNKNOWN_NOT_NEEDED',fixed_rest_all_I=True))
 checks=[]
 for mu in range(4):
  for t in S:
   f=support([((t,0,0,0),mu)])
   at=lambda t,elec=False:any(x[0]==t and (not elec or ij[0]==0) for x,ij in f)
   why=("zero_source" if not at(0) else "zero_spatial_sum_chi" if not at(2) else
        "zero_electric_T_finite_difference" if not (at(1,True) or at(3,True)) else None)
   need(why is not None,'one-link geometry unexpectedly not degenerate')
   checks.append((mu,t,why))
 # Candidate with one fixed nonidentity spectator: at t=0 spatial axis1;
 # integrate independent link at t=1 same axis. With q1=I this is a known
 # centered Pf pivot; symbolic geometry only requests actual changed-plaquette marks.
 t0,t1=((0,0,0,0),1),((1,0,0,0),1)
 f=support([t0,t1]); assert any(x[0]==2 for x,p in f)
 assert any(x[0]==1 and p[0]==0 for x,p in f)
 print(json.dumps(dict(source_pin=PIN,normalized_law='fixed rest I, original one-link W*Pf and orientation',
  actual_conditional_controls=ans,centered_obstructions=checks,
  next_geometry='fix t=0 spatial mu=1 q=(3/5,0,0,4/5); vary t=1 same mu/location, both source/sink supports; absent directed cross-link 12 RHS and clover border solves, no D sign',
  scope='conditional fixed-rest not full Gibbs, no stationary or B08 acceptance'),indent=2))
if __name__=='__main__':main(sys.argv[1])
