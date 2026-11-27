"""Read-only replay admission estimator, not a sampler or a production scheduler."""
from dataclasses import dataclass
from fractions import Fraction as F
from math import floor
from pathlib import Path
import hashlib,json,sys
BENCH_SHA="22c70ae0fd4f361c1e4d3b760a2ec9ab5555555b983e39ca19fad8de1741b4ed"
SETUP_SHA="f339a24e015310ee0dfd9c4a2e2a0959c21b2bef2503f38ba5ad1f354394faaa"
def pinned(p,h):
 b=Path(p).read_bytes()
 if hashlib.sha256(b).hexdigest()!=h:raise ValueError("timing pin")
 return json.loads(b,parse_float=F)
def cal(a,b):
 m=pinned(a,BENCH_SHA); s=pinned(b,SETUP_SHA)
 if not m.get("intervals_cross_check") or m.get("sampling"):raise ValueError("bad benchmark scope")
 setup=1000*s["subtotal_seconds"]
 save=min(x["total_ms"] for x in m["results"]["fresh"])-max(x["total_ms"] for x in m["results"]["compose"])
 if save<=0:raise ValueError("no matched inclusive saving")
 return setup,save
@dataclass(frozen=True)
class Key:
 field:str
 mass:tuple
 port:tuple
 native:str
@dataclass(frozen=True)
class Request:
 event_id:str
 key:Key
 desired:str # same or compose
 original:str
 transition:str
 cert_hash:str
 work_digest:str # canonical same-work content identity, not newly assigned event ID
 possible_not_guaranteed:bool=False
def admission(items,lookup,cache_origin,setup,saving,spare_bytes,ports=3):
 """lookup(event, origin) is independent trusted workflow, not caller self-attestation.
 Returns 'valid-stationary', 'valid-composed' or refusal for exactly current mass/field/port.
 """
 if len({x.event_id for x in items})!=len(items):raise ValueError("duplicate request")
 if setup<0 or saving<=0 or ports<1:raise ValueError("invalid cal")
 needed=max(6,1+floor(setup/saving))
 count=0;rejects={};work=set()
 for x in items:
  if x.possible_not_guaranteed:
   rejects[x.event_id]="unknown history/branch";continue
  valid=lookup(x,cache_origin) if lookup is not None else None
  expect="valid-stationary" if x.desired=="same" and x.key.field==cache_origin else "valid-composed" if x.desired=="compose" and x.original==cache_origin and x.transition else None
  if expect is None or valid!=expect:
   rejects[x.event_id]="failed independent exact-key/current-background proof";continue
  if not x.work_digest or x.work_digest in work:
   rejects[x.event_id]="duplicate computational work";continue
  work.add(x.work_digest);count+=1
 needed_mem=ports*2986112
 accept=count>=needed and spare_bytes>=needed_mem
 return dict(decision="prefetch" if accept else "on-demand",hits=count,cutoff=needed,bytes_lower=needed_mem,
  projected_net_ms=float(count*saving-setup),rejections=rejects,cache_hint_only=True)
if __name__=="__main__":
 prep,delta=cal(*sys.argv[1:3]); print(json.dumps(dict(setup_ms=float(prep),matched_conservative_empirical_saving_ms=float(delta),strict_break_even=max(6,1+floor(prep/delta)),sampling=False)))
