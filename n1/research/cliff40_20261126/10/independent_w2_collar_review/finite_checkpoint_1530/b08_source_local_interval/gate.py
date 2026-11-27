"""Confidence wiring; injected verifier is a trusted application dependency, not a receipt flag."""
from fractions import Fraction as F
import re
from dataclasses import dataclass
HEX=r"[a-f0-9]{64}"
KEYS=frozenset(("protocol","runner_digest","roster_digest","deployed_mass_ratio","target_law","coordinate","clip","tape_design_digest","failure_policy_digest"))
BOUND_KEYS=("mix_bias","arithmetic_bias","kernel_bias","clip_bias","trajectory_variance")
@dataclass(frozen=True)
class Bounds:
 scope: tuple
 values: tuple
 def get(self,k): return dict(self.values)[k]
def scope(d):
 if type(d) is not dict or set(d)!=KEYS: raise ValueError("incomplete bound scope")
 for k in [k for k in d if k.endswith("_digest")]:
  if type(d[k]) is not str or not re.fullmatch(HEX,d[k]): raise ValueError("unsealed scope "+k)
 ratio=d["deployed_mass_ratio"]
 if type(ratio) not in (tuple,list) or len(ratio)!=2 or any(type(v) is not int for v in ratio) or ratio[1]<=0: raise ValueError("wrong exact mass")
 normalized=F(*ratio)
 if tuple(ratio)!=(normalized.numerator,normalized.denominator) or not F(-1,41472)<=normalized<=0: raise ValueError("outside mass scope")
 if type(d["clip"]) is not int or d["clip"]<=0 or any(type(d[k]) is not str or not d[k] for k in ("protocol","target_law","coordinate")): raise ValueError("incomplete law/scope")
 return tuple(sorted({**d,"deployed_mass_ratio":tuple(ratio)}.items()))
def resolve(d, evidence, independently_verified_lookup):
 """Lookup verifier: (evidence digest, bound key, canonical scope) -> exact Fraction or None.
 Ordinary input artifact only supplies addresses. The trusted verifier independently accepts the underlying source, number, law and scope.
 """
 s=scope(d)
 if independently_verified_lookup is None or type(evidence) is not dict or set(evidence)!=set(BOUND_KEYS): raise ValueError("missing independent bias/variance sources")
 seen=[]
 for k in BOUND_KEYS:
  h=evidence[k]
  if type(h) is not str or not re.fullmatch(HEX,h): raise ValueError("unsealed proof "+k)
  z=independently_verified_lookup(h,k,s)
  if type(z) is not F or z<0 or (k=="trajectory_variance" and z>d["clip"]**2): raise ValueError("unverified witness "+k)
  seen.append((k,z))
 return Bounds(s,tuple(seen))
def shift_finite_envelope(d,evidence,independently_verified_lookup,low,high):
 b=resolve(d,evidence,independently_verified_lookup)
 if type(low) is not F or type(high) is not F or low>high: raise ValueError("wrong bound type/scope")
 u=sum(b.get(k) for k in BOUND_KEYS if k!="trajectory_variance")
 return low-u,high+u
