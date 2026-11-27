from fractions import Fraction as F
from pathlib import Path
from itertools import chain
import json,hashlib,sys
P="5f14faec4982db5b56e6f00270164140345aee9268325047c4247b9d14be37e3"
def main(p):
 b=Path(p).read_bytes(); assert hashlib.sha256(b).hexdigest()==P
 c=json.loads(b); inv=[[F(v) for v in r] for r in c["inverse_response_matrix"]];ch=c["channels"]
 electr=[i for i,(a,b) in enumerate(ch) if a==b and a[0]==0]; assert len(electr)==3
 w=[-sum(inv[i][j] for i in electr)/3 for j in range(21)]
 assert w[-1]==0 and len(c["probes"])==21
 count=[sum(int(k)**2 for _,_,k in q["links"]) for q in c["probes"]]
 qplus=[F(int(n),8) for n in count[:20]]+[F(0)]
 gain=sum(a*b for a,b in zip(w,qplus))
 # Observable of the actual frozen probe program at a frozen native prediction +I or -I.
 assert gain!=0
 # An adversarial distribution of per-edge scalar alignment gives exact L1 norm;
 # single degenerate edge with known maximal signed contribution suffices.
 weights={}
 for i,row in enumerate(c["probes"][:20]):
  for pos,d,k in row["links"]:
   z=(tuple(pos),d)
   weights[z]=weights.get(z,F(0))+w[i]*int(k)**2/8
 assert sum(weights.values())==gain
 at=max(weights,key=lambda k:abs(weights[k])); loc=weights[at]
 l1=sum(map(abs,weights.values())); reserve=abs(gain)-l1/200
 assert reserve>F(1,20)
 print(json.dumps(dict(pinned_sha=P,projector="C16 electric beta_E, authentic 21 native probes",period=c["period"],q_all_center_plus_derivative_per_penalty=str(gain),q_all_center_minus_derivative_per_penalty=str(-gain),conditional_range_fails_positive_lower=True,native_terminal_link_union=len(weights),largest_single_link=[list(at[0]),at[1]],largest_single_link_absolute_gain=float(abs(loc)),projected_total_l1=float(l1),provisional_positive_center_bias_budget=0.005,provisional_fixed_Q_projected_reserve_lower=float(reserve),integrated_H3_claim=False),sort_keys=True))
if __name__=="__main__":main(sys.argv[1])
