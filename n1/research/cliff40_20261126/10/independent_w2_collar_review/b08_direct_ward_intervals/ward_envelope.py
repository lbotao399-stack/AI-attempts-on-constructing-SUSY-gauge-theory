"""Exact algebra on independently certified clipped absolute-measure intervals."""
import argparse
from dataclasses import dataclass
from fractions import Fraction as F
import json

CAP = F(1,41472)
# First mode returns normalized signed intervals. The second returns sign-weighted
# absolute-law mean combinations; signs and B/D are unchanged by the common q^-2.
MODES = {
    "direct_target_abs_clipped_bounds": (F(4,10**484), "signed-normalized"),
    "direct_target_absolute_law_sign_weighted_clipped_bounds":
        (F(1,10**484), "unnormalized-sign-weighted; divide D,B by E_abs[sign]^2 for signed magnitudes"),
}
PROTOCOL = {"N":6,"beta":8,"boundary":"AP-time","sink_t":2,
            "origins":[0,21,111,126],"clip_cap":14120000000,"channel_protocol":"markov-53-unmodified-18"}

@dataclass(frozen=True)
class I:
    lo: F
    hi: F
    def __post_init__(self):
        if self.lo>self.hi: raise ValueError("reversed interval")
    def __sub__(self,x):
        return I(self.lo-x.hi,self.hi-x.lo)
    def __mul__(self,x):
        r=(self.lo*x.lo,self.lo*x.hi,self.hi*x.lo,self.hi*x.hi)
        return I(min(r),max(r))
    def __truediv__(self,x):
        if x.lo<=0<=x.hi:raise ValueError("denominator not separated")
        return self*I(1/x.hi,1/x.lo)
    def sign(self):
        return 1 if self.lo>0 else -1 if self.hi<0 else 0
    def view(self):
        return [str(self.lo),str(self.hi)]

def rat(v):
    if type(v) not in (str,int):raise ValueError("use rational strings, not floats")
    return F(v)

def interval(pair, inflate):
    if type(pair) is not list or len(pair)!=2:raise ValueError("expect [lo,hi]")
    z=I(*map(rat,pair))
    return I(z.lo-inflate,z.hi+inflate)

def evaluate(record):
    if record["protocol"]!=PROTOCOL:
        raise ValueError("unmatched original protocol")
    selected=record["estimator"]
    if selected not in MODES:
        raise ValueError("old base reweight and raw point archives are not interval input")
    inflate, scale = MODES[selected]
    m=rat(record["mass"])
    if abs(m)>CAP:raise ValueError("outside proved signed-transfer box")
    methods=record["probes"]
    if set(methods)!=set(("electric","magnetic","full")):
        raise ValueError("expected all original probes")
    out={"mass":str(m),"mode":"exact propagation of supplied intervals; does not authenticate sampling","scale":scale}
    for name in ("electric","magnetic","full"):
        rows=methods[name]
        if set(rows)!=set(("chi","tau","s")) or any(len(rows[k])!=2 for k in rows):
            raise ValueError("original two-projection row shape required")
        c,t,s=([interval(q,inflate) for q in rows[k]] for k in ("chi","tau","s"))
        d=c[0]*t[1]-c[1]*t[0]
        b=s[1]*t[0]-s[0]*t[1]
        out[name]={"D":d.view(),"B":b.view(),"D_sign":d.sign(),"B_sign":b.sign(),
                   "ratio":(b/d).view() if d.sign() else None}
    return out

def endpoints(first,second,probe):
    if probe not in ("electric","magnetic","full"):raise ValueError("unknown probe")
    if first["estimator"]!=second["estimator"]:raise ValueError("fixed envelope mode required")
    a,b=evaluate(first),evaluate(second)
    if F(a["mass"])>=F(b["mass"]):raise ValueError("ordered distinct masses required")
    k=a[probe]["B_sign"]*b[probe]["B_sign"]==-1
    return {"opposite_numerator_endpoint_signs_from_supplied_bounds":k,
            "ward_ratio_bracket":None,
            "required_next":"separate D from zero over the whole interval, not just at its endpoints"}
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("record")
    a=p.parse_args()
    with open(a.record,encoding="utf-8") as f:
        print(json.dumps(evaluate(json.load(f)),indent=2))
