"""Conditional exact-rational mass-interval denominator control for explicit #53 replay."""
import argparse,hashlib,json,re
from fractions import Fraction as Q
from pathlib import Path
HEX=re.compile(r"[0-9a-f]{64}")
SCHEMA="bounded-ward-denominator-envelope-v1"
RAW="raw_D_common_envelope"
def need(v,m):
    if not v:raise ValueError(m)
def sha(d):return hashlib.sha256(d).hexdigest()
def rational(v):
    need(type(v) is str,"envelope numbers must be exact rational strings")
    x=Q(v)
    need(str(x)==v,"envelope numbers must be canonical rational strings")
    return x
def nonneg(v):
    x=rational(v);need(x>=0,"negative error or slope");return x
def digest(v):
    need(type(v) is str and HEX.fullmatch(v),"missing or invalid provenance SHA256")
    return v
def keys(x,k):
    need(type(x) is dict and set(x)==set(k.split()),"unexpected or missing schema keys")
def piece_min(a,b,L,width):
    # Min_{x in [0,w]} max(a-L*x, b-L*(w-x)).
    if L==0:return max(a,b)
    x=max(Q(0),min(width,(a-b+L*width)/(2*L)))
    return max(a-L*x,b-L*(width-x))
def enclose(a,b,L,width):
    lo=piece_min(a[0],b[0],L,width)
    hi=-piece_min(-a[1],-b[1],L,width)
    return lo,hi
def to_json(x):
    return json.dumps(x,sort_keys=True,indent=2,default=str)
def validate_law(report):
    law=report["law"]
    keys(law,"roster_schema mass_roster_sha256 masses side beta source_sites haar_probability pure_sweeps fraction")
    need(law["roster_schema"]=="bounded-ward-explicit-v1","expected an explicit v1 law")
    d=json.dumps(law,sort_keys=True,separators=(",",":")).encode("ascii")
    need(sha(d)==report["law_sha256"],"archive law hash mismatch")
    m=law["masses"]
    need(type(m) is list and len(m)>=3 and all(type(s) is str for s in m),"invalid roster")
    need(sha(json.dumps(m,separators=(",",":")).encode("ascii"))==law["mass_roster_sha256"],
        "archive mass roster hash mismatch")
    x=list(map(rational,m))
    need(all(l<r for l,r in zip(x,x[1:])),"mass roster must be strictly increasing")
    need([row["mass"] for row in report["mass_results"]]==m,"report mass rows do not match roster")
    return m,x

def run(data,spec):
    r=json.loads(data); masses,x=validate_law(r)
    keys(spec,"schema analyzer_report_sha256 law_sha256 units stratum target_scope nodes edges")
    need(spec["schema"]==SCHEMA and spec["units"]==RAW,"wrong envelope schema or denominator units")
    need(spec["analyzer_report_sha256"]==sha(data),"envelope is not bound to these exact replay bytes")
    need(spec["law_sha256"]==r["law_sha256"],"envelope is not for this roster law")
    label=spec["stratum"]
    need(type(label) is str and label in ("cold","hot","balanced"),"invalid stratum")
    need(spec["target_scope"] in ("window_estimator","target_signed_law_conditional"),
         "invalid or missing target scope")
    need(type(spec["nodes"]) is list and [n["mass"] for n in spec["nodes"]]==masses,
         "node errors must exactly cover signed mass roster")
    node=[]
    for n,v in zip(spec["nodes"],r["mass_results"]):
        keys(n,"mass absolute_error proof_sha256")
        p=digest(n["proof_sha256"])
        center=rational(v["strata"][label]["raw_D"])
        e=nonneg(n["absolute_error"])
        node.append(dict(mass=n["mass"],interval=(center-e,center+e),proof_sha256=p))
    need(type(spec["edges"]) is list and len(spec["edges"])==len(x)-1,"edges must cover each adjacent pair")
    # Propagate constraints across the whole chain, not independently at each edge.
    # Endpoint boxes might be pairwise compatible but demand incompatible middle values.
    caps=[]
    for i,e in enumerate(spec["edges"]):
        need(type(e) is dict and "absolute_slope" in e,"missing edge slope")
        caps.append(nonneg(e["absolute_slope"])*(x[i+1]-x[i]))
    tightened=[n["interval"] for n in node]
    def narrow(i,j,cap):
        lo,hi=tightened[i];a,b=tightened[j]
        tightened[i]=(max(lo,a-cap),min(hi,b+cap))
    for i in range(1,len(x)):narrow(i,i-1,caps[i-1])
    for i in reversed(range(len(x)-1)):narrow(i,i+1,caps[i])
    compatible=all(lo<=hi for lo,hi in tightened)
    for j,v in enumerate(node):v["tightened_interval"]=tightened[j] if compatible else None
    edges=[]
    for i,e in enumerate(spec["edges"]):
        keys(e,"left right absolute_slope derivative_proof_sha256 tail_status tail_absolute tail_proof_sha256")
        l,h=masses[i:i+2]
        need((e["left"],e["right"])==(l,h),"edge is out of order or not adjacent")
        L=nonneg(e["absolute_slope"]);p=digest(e["derivative_proof_sha256"])
        width=x[i+1]-x[i]
        a,b=tightened[i],tightened[i+1]
        # Inconsistent endpoint constraints can falsely appear stronger if just enveloped.
        feasible=compatible and max(a[0]-b[1],b[0]-a[1],Q(0))<=L*width
        contained=enclose(a,b,L,width) if feasible else None
        tail=e["tail_status"]
        if tail=="unresolved":
            need(e["tail_absolute"] is None and e["tail_proof_sha256"] is None,
                 "unresolved tail cannot carry an asserted bound")
            combined=None
        elif tail=="bounded":
            eps=nonneg(e["tail_absolute"]);digest(e["tail_proof_sha256"])
            combined=(contained[0]-eps,contained[1]+eps) if contained else None
        else:raise ValueError("tail status must be bounded or unresolved")
        sg=1 if combined and combined[0]>0 else -1 if combined and combined[1]<0 else 0
        state=("inconsistent_envelope" if not feasible else "unresolved_tail" if tail=="unresolved"
               else "conditional_sign" if sg else "unresolved_sign")
        edges.append(dict(left=l,right=h,state=state,retained_D_interval=contained,
             target_D_interval=combined,conditional_sign=sg,derivative_proof_sha256=p,
             tail_status=tail,tail_proof_sha256=e["tail_proof_sha256"]))
    signs={e["conditional_sign"] for e in edges}
    uniform=next(iter(signs)) if signs in ({1},{-1}) else None
    return dict(law_sha256=r["law_sha256"],report_sha256=sha(data),units=RAW,stratum=label,
                target_scope=spec["target_scope"],conditioned_uniform_sign=uniform,
                nodes=node,edges=edges,
                scope="The algebra verifies only the supplied deterministic envelope. Evidence hashes label but do not prove premises. No stationary confidence, physical Ward acceptance or probability coverage.")
def main(argv=None):
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("analyzer_report",type=Path);p.add_argument("envelope",type=Path)
    a=p.parse_args(argv)
    try:print(to_json(run(a.analyzer_report.read_bytes(),json.loads(a.envelope.read_bytes()))))
    except (ValueError,KeyError,TypeError,ZeroDivisionError,OSError) as e:p.error(str(e))
if __name__=="__main__":main()

