"""Externally supplied fixed proposal and threshold; no RNG, state change or execution mode."""
from fractions import Fraction as F
from pathlib import Path
import hashlib,json,sys
import numpy as np
from ratio import load_pivot,PIN,CANON,ad,cp,cn,enclosure,pf,independent_det
from gram import pt,add,mul,neg
SUPSHA="0a38aaa63dad7a955a77b049b390ab20c175ad710613e66d6504d8919792a5e8"
def guard(x):
 if not x:raise ValueError("qualification input or directed evidence invalid")
def sha(b):return hashlib.sha256(b).hexdigest()
def canonical(d):return json.dumps(d,sort_keys=True,separators=(",",":"),allow_nan=False).encode()
def pairs(seq):
 out={}
 for k,v in seq:
  if k in out:raise ValueError("duplicate request key")
  out[k]=v
 return out
def fixed(d):
 guard(set(d)=={"protocol","mass_exact","field_sha256","link","proposal","uniform"} and d["protocol"]=="B08-fixed-comparison-v1")
 guard(d["field_sha256"]==PIN and d["mass_exact"]=="-222399981598543/9223372036854775808" and d["link"]==[0,6,2])
 def rational(x):
  guard(type(x) is str)
  f=F(x);guard(str(f)==x)
  return f
 guard(type(d["proposal"]) is list and len(d["proposal"])==4)
 q=tuple(map(rational,d["proposal"])); u=rational(d["uniform"])
 guard(sum(f*f for f in q)==1 and 0<u<1)
 return q,u
def qualify(req,p,raw,sup):
 d=json.loads(req,object_pairs_hook=pairs);q,u=fixed(d)
 if sha(raw)!=PIN or sha(sup)!=SUPSHA:raise ValueError("unsealed source or upper envelope")
 a0=json.loads(p,object_pairs_hook=pairs); proof={k:v for k,v in a0.items() if k not in ("solve_iterations","solve_and_setup_seconds","verification_seconds")}
 guard(sha(canonical(proof))==CANON)
 a=load_pivot(p); b=json.loads(sup); guard(a["orientation"]==1 and b["all_quaternion_orientation_positive"])
 M=F(b["uniform_ratio_upper_exact"]);threshold=M*u
 c=a["compressed_complex_centers"]; rr=a["compressed_component_radii"]
 Z=[[cp(0.) for i in range(12)] for j in range(12)]
 for i in range(12):
  for j in range(i+1,12):
   xi=tuple(add(pt(c[i][j][t]),(-rr[i][j],rr[i][j])) for t in range(2))
   yi=tuple(neg(add(pt(c[j][i][t]),(-rr[j][i],rr[j][i]))) for t in range(2))
   z=tuple((max(s0,t0),min(s1,t1)) for (s0,s1),(t0,t1) in zip(xi,yi));guard(all(lo<=hi for lo,hi in z))
   Z[i][j]=z;Z[j][i]=cn(z)
 old=tuple(F(float(f)) for f in np.frombuffer(raw,dtype="<f8").reshape(1296,4,4)[0,2])
 before,after=ad(old),ad(q)
 A=[[cp(0.) for i in range(24)] for j in range(24)]
 for i in range(12):
  A[i][:12]=Z[i][:];A[i][i+12]=cp(1);A[i+12][i]=cp(-1)
 for s in range(2):
  for i in range(3):
   for j in range(3):
    x=12+3*s+i;y=18+3*s+j;A[x][y]=enclosure(before[i][j]-after[i][j]),pt(0.);A[y][x]=cn(A[x][y])
 d2=independent_det(A,Z); r,sw,piv=pf(A); sq=mul(r[0],r[0])
 guard(r[0][0]>0 and r[1][0]<=0<=r[1][1] and d2[0][0]>0 and d2[1][0]<=0<=d2[1][1])
 guard(d2[0][0]<=sq[1] and sq[0]<=d2[0][1])
 lo,hi=map(lambda x:F(float(x)),r[0])
 decision="CERTIFIED_PASS" if threshold<lo else "CERTIFIED_FAIL" if threshold>=hi else "UNRESOLVED_REFINE_SAME_INPUTS"
 return dict(protocol="B08-fixed-comparison-v1",request_sha256=sha(canonical(d)),qualification_only=True,
  seed=810011,field_sha256=PIN,link=[0,6,2],mass_exact=a["mass_exact"],ratio_outer_binary64=list(map(float,r[0])),
  ratio_lo_exact=str(lo),ratio_hi_exact=str(hi),independent_det_outer=list(map(float,d2[0])),
  uniform_threshold_exact=str(u),scaled_comparison_exact=str(threshold),envelope_exact=str(M),
  result=decision,proposal_external_input=True,random_drawn=False,accepted_chain_step=False,native_sampler_executed=False)
if __name__=="__main__":
 args=[Path(x).read_bytes() for x in sys.argv[1:]]
 print(canonical(qualify(*args)).decode())
