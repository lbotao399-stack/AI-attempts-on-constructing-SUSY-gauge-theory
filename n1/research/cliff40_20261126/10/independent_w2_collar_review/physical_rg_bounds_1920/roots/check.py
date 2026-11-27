from fractions import Fraction as Q
import hashlib,json,sys
from pathlib import Path
SRC="0bf6af188dd18d4509b4247fbc49d7d70179af4b1e06202509b23b76b2899e7a"
def bracket(R,r,b,a,g_c,e_c,s,h,d,e_d,B,e_B,z,r_match,G):
 if min(R,r,b,s,d,z)<=0 or min(a,g_c,e_c,h,e_d,B,e_B,r_match,G)<0 or e_d>=d:return None
 EC=b*R-(g_c+a*r+e_c)
 quotient=e_B/(d-e_d)+B*e_d/(d*(d-e_d))
 EM=s*r-G-(z*quotient+r_match+h*e_c/b)
 return dict(coupling_margin=str(EC),soft_mass_margin=str(EM),inverse_beta_slope=str(1/b),root_condition_floor=str(b*s),passes=EC>0 and EM>0)
def main(inp):
 assert hashlib.sha256(inp).hexdigest()==SRC and "fixed physical coupling" in inp.decode()
 d=bracket(Q(1),Q(1,10),Q(1),Q(1,2),Q(1,20),Q(1,20),Q(1,2),Q(1,8),Q(1),Q(1,10),Q(1,50),Q(1,100),Q(1),Q(1,100),Q(1,100))
 assert d["passes"]
 assert bracket(Q(1),Q(1,10),Q(1),Q(1,2),Q(1,20),Q(1,20),Q(1,2),Q(1,8),Q(1),Q(1,10),Q(1,50),Q(1,100),Q(1),Q(1,20),Q(1,100))["passes"] is False
 # Mimic independent frozen-beta mass signs and nonzero denominator, fail on true physical coupling chart.
 r=Q(1,10); eps=Q(1,100)
 C=lambda beta,m: beta-m
 W=lambda beta,m: m-beta+eps
 assert all(C(-1,m)<0<C(1,m) for m in (-r,r))
 assert W(0,-r)<0<W(0,r)
 assert W(-r,-r)==W(r,r)==eps
 # Same probes: c=(1,0), tau=(0,1), s=(−W,0) yields delta=1 and W.
 # Small regulator residue alone insufficient on shrinking mass strip.
 for N in (12,24,48):
  rad=Q(1,N**2); err=Q(1,N)
  assert (-rad+err)>0 and (rad+err)>0
 print(json.dumps(dict(archived_issue_sha=SRC,scope="conditional exact algebra only",example=d,negative_controls=["regulator budget exhausts signs","fixed-beta signs vanish on fixed-output curve","vanishing residual exceeds shrinking mass bracket"],physical_family=False),sort_keys=True))
if __name__=="__main__":main(Path(sys.argv[1]).read_bytes())
