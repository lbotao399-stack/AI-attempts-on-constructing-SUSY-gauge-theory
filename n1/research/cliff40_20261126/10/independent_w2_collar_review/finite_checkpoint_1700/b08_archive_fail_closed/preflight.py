from pathlib import Path
from fractions import Fraction as F
import gzip,json,hashlib,sys,zlib
PIN="122c84857b061cb57d70aa39955283a4a0ee2fd7c3a6b217f088e59a25c0ccbd"
RAW="8f563eee12013fc8caef99aa8c1d50d660acc448a1fe7e8b47465e5fd7bc68b5"
CERT="bf0236757a596b241ddd66113e3d4c8fd21596c09d34772498424d01c6d140ec"
def sha(b):return hashlib.sha256(b).hexdigest()
def preflight(archive,field,seed=810011,m=F(-7,8)):
 if sha(archive)!=PIN or sha(field)!=RAW: raise ValueError("different original archive/field")
 picked=[]
 for line in gzip.decompress(archive).splitlines():
  payload,body=line.rsplit(b" ",1)
  if int(body)!=zlib.crc32(payload):raise ValueError("archive CRC")
  r=json.loads(payload)
  if r.get("kind")=="certificate" and r.get("seed")==seed:picked.append((sha(payload),r))
 if len(picked)!=1:raise ValueError("not a pinned archive case")
 h,c=picked[0]
 if h!=CERT or F(c["mass"])!=m or c["N"]!=6 or c["job"]!="5802500" or c["dimension"]!=7776 or not c["normalized_sample_certified"]:raise ValueError("certificate scope mismatch")
 if not(c["lower"]["negative"]==c["upper"]["negative"]==c["negative"]==3886):raise ValueError("cannot identify H gap")
 mu=F(c["margin"])-F(c["sample_error"])
 assert mu>0 and F(c["shift"])>mu
 # Archived margin already accounts for matrix/shift factors; subtract sample perturbation to reach normalized raw field.
 alpha=4+m
 cheap=F(643,32768)+m
 if cheap>0:raise AssertionError("fixture unrelated: cheap uptake should not certify this case")
 inverse=(1+4/alpha)**2*max(1/alpha,alpha/mu)
 sign=-1 if ((c["negative"]-3888)//2)%2 else 1;assert sign==-1
 # Each Z component error ≤4*inverse*r; matrix spectral error ≤12 sqrt(2) entry error.
 # Use sqrt(2)≤3/2, to guarantee 1e-6 for compressed norm error independent of directional correlations.
 residual_goal=F(1,1_000_000)/(72*inverse)
 return dict(seed=seed,field_sha=RAW,mass=str(m),edge=[0,6,2],cheap_floor=str(cheap),nearzero_accretive_path="FAIL_CLOSED",universal_conditional_cap="NOT_EVALUATED",
 schur_gap_from_archived_factor_attestation=str(mu),native_pivot_orientation_from_attestation=sign,inverse_upper_exact=str(inverse),inverse_upper=float(inverse),
 residual_goal_full_directed_per_rhs=float(residual_goal),
 full_directed_solve_done=False,stochastic_samples=0)
if __name__=="__main__":
 a=Path(sys.argv[1]).read_bytes();f=Path(sys.argv[2]).read_bytes()
 for data,raw,m in [(a+b"x",f,F(-7,8)),(a,f+b"x",F(-7,8)),(a,f,F(-1,2))]:
  try:preflight(data,raw,m=m)
  except ValueError:pass
  else:raise AssertionError("mismatched proof accepted")
 print(json.dumps(preflight(a,f),sort_keys=True))
