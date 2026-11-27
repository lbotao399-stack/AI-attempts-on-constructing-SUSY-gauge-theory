"""Exact finite-window replay for bounded_ward_explicit v1, not confidence."""
import argparse,gzip,hashlib,json,math,zlib
from collections import defaultdict
from fractions import Fraction as Q
from itertools import permutations
from pathlib import Path

KIND="bounded_ward_explicit"
SCHEMA="bounded-ward-explicit-v1"
LAW_FIELDS=("roster_schema","mass_roster_sha256","masses","side","beta","source_sites",
            "haar_probability","pure_sweeps","fraction")
def require(check,msg):
    if not check: raise ValueError(msg)
def finite(x):
    return type(x) in (int,Q)
def dump(obj):
    return json.dumps(obj,sort_keys=True,separators=(",",":"),
                      default=lambda x:str(x) if type(x) is Q else x)
def sha(data):return hashlib.sha256(data).hexdigest()

def validate_law(r):
    require(r.get("kind")==KIND and r.get("roster_schema")==SCHEMA and "dry_run" not in r,
            "not a live-shaped explicit v1 archive record")
    ms=r["masses"]
    require(type(ms) is list and 3<=len(ms)<=64 and all(type(x) is str for x in ms),
            "analyzer requires 3–64 canonical masses")
    vals=[Q(x) for x in ms]
    require(ms==list(map(str,vals)) and all(a<b for a,b in zip(vals,vals[1:])),
            "noncanonical or unordered roster")
    doubles=list(map(float,vals))
    require(all(map(math.isfinite,doubles)) and all(a<b for a,b in zip(doubles,doubles[1:])),
            "invalid realized binary64 roster")
    require(r["mass_roster_sha256"]==sha(json.dumps(ms,separators=(",",":")).encode("ascii")),
            "mass roster signature mismatch")
    require(type(r["side"]) is int and r["side"]==6 and type(r["source_sites"]) is list
            and all(type(x) is int for x in r["source_sites"])
            and r["source_sites"] in ([0,21,111,126],list(range(216))),"invalid geometry or origins")
    require(type(r["pure_sweeps"]) is int and r["pure_sweeps"]>=0,"invalid warmup")
    for k in ("beta","haar_probability","fraction"):
        require(finite(r[k]),"invalid numeric metadata")
    require(r["beta"]>=0 and 0<r["haar_probability"]<=1 and 0<r["fraction"]<=1,
            "invalid beta or transition parameter")
    return {k:(Q(r[k]) if k in ("beta","haar_probability","fraction") else r[k]) for k in LAW_FIELDS}

def marks(r,M):
    w=r["signed_weight"]; c=r["signed_channels"]
    require(type(w) is list and len(w)==M and type(c) is list and len(c)==M,"roster/record shape mismatch")
    values=[]; maxima=[]
    for weight,m in zip(w,c):
        require(type(m) is list and len(m)==3 and all(type(p) is list and len(p)==3 and
                 all(type(v) is list and len(v)==2 for v in p) for p in m),"native array shape mismatch")
        flat=[weight]+[value for p in m for v in p for value in v]
        require(all(finite(f) and abs(f)<=1 for f in flat),"invalid unbounded signed mark")
        maxima.append(max(map(abs,flat)))
        values.append([Q(weight)]+[Q(v) for sink in m[2] for v in sink])
    require(abs(sum(maxima)-1)<=Q(1,10**12),"common envelope normalization mismatch")
    return values

def load(paths):
    series={}; owners={}; law=None; archives=[]; latest={}
    for path in paths:
        data=path.read_bytes()
        raw=gzip.decompress(data) if data.startswith(b"\x1f\x8b") else data
        lines=raw.splitlines()
        require(bool(lines),"empty archive")
        archives.append(dict(compressed_sha256=sha(data),record_sha256=sha(raw),records=len(lines)))
        for l in lines:
            payload,crc=l.rsplit(b" ",1)
            require(zlib.crc32(payload)==int(crc),"record CRC32 mismatch")
            r=json.loads(payload,parse_float=Q,parse_constant=lambda _:None)
            current=validate_law(r)
            if law is None:law=current
            require(law==current,"cross-law input blocked (mass grid, beta, sources or transition config)")
            s,t=r["seed"],r["step"]
            require(type(s) is int and s>=0 and type(t) is int and t>=0,"invalid seed or step")
            require(type(r["job"]) is str and bool(r["job"]),"invalid job identity")
            require(type(r["accepted"]) is bool and r["proposal"] in ("initial","wilson","haar"),
                    "invalid proposal identity")
            require(all(finite(r[k]) for k in ("log_envelope","wilson_price","trial_residual"))
                    and r["trial_residual"]>=0 and 0<=r["wilson_price"]<=12*r["side"]**4,
                    "invalid numerical receipt")
            id=(str(path.resolve()),r["job"])
            require(s not in owners or owners[s]==id,"duplicate seed across job or archive")
            owners[s]=id
            lane=series.setdefault(s,[])
            require(t==len(lane),"duplicate, out-of-order or noncontiguous seed step")
            require((r["proposal"]=="initial")== (t==0) and (t>0 or r["accepted"]),
                    "inconsistent initialization")
            m=marks(r,len(law["masses"]))
            residence=(r["signed_weight"],r["signed_channels"],r["wilson_price"],r["log_envelope"])
            if not r["accepted"]:
                require(residence==latest[s],"rejected proposal mutated retained state")
            latest[s]=residence
            lane.append(m)
    require(bool(series),"empty archive collection")
    return law,series,archives

def mean(seq):
    v=list(seq)
    require(bool(v),"no observations")
    return sum(v)/Q(len(v))

def wedge(x,y):return x[0]*y[1]-x[1]*y[0]
def sign(x):return (x>0)-(x<0) if x is not None else None

def summarize(law,series,archives,first,last):
    require(1<=first<=last,"window must be a nonempty inclusive positive step interval")
    require(all(last<len(v) for v in series.values()),"window outside one or more seed histories")
    seeds=sorted(series)
    groups={"cold":[s for s in seeds if s%2==0],"hot":[s for s in seeds if s%2==1]}
    require(all(len(g)>=2 for g in groups.values()),"need >=2 distinct seeds per initialization")
    M=len(law["masses"])
    avg={s:[[mean(series[s][t][i][j] for t in range(first,last+1))
              for j in range(7)] for i in range(M)] for s in seeds}
    out=[]
    for i,mass in enumerate(law["masses"]):
        pairs=defaultdict(list)
        for u,v in permutations(seeds,2):
            xy=avg[u][i];zt=avg[v][i]
            pairs[u%2,v%2].append((wedge(xy[1:3],zt[3:5]),wedge(zt[3:5],xy[5:7])))
        strata={k:[mean(term[j] for term in p) for j in range(2)] for k,p in pairs.items()}
        zz=[mean(avg[s][i][0] for s in groups[k]) for k in ("cold","hot")]
        results={}
        for k,d,b,z in (
            ("cold",*strata[0,0],zz[0]),
            ("hot",*strata[1,1],zz[1]),
            ("balanced",*[mean(t[j] for t in strata.values()) for j in range(2)],mean(zz)),
        ):
            results[k]={"Z":z,"raw_D":d,"raw_B":b,
                        "D":d/z**2 if z else None,"B":b/z**2 if z else None,
                        "D_sign":sign(d),"B_sign":sign(b),"Z_sign":sign(z)}
        compar={}
        for k in ("Z","D","B"):
            a=results["cold"][k];b=results["hot"][k]
            compar[k]={"both_defined":a is not None and b is not None,
                       "same_nonzero_sign":a is not None and b is not None and sign(a)!=0 and sign(a)==sign(b),
                       "cold_minus_hot":a-b if a is not None and b is not None else None}
        out.append(dict(mass=mass,strata=results,comparison=compar))
    return {"law":law,"law_sha256":sha(dump(law).encode("ascii")),"archives":archives,
            "seed_ids":groups,"inclusive_window":[first,last],"mass_results":out,
            "ordered_strata_pair_counts":{f"{x}{y}":len(v) for (x,y),v in sorted(pairs.items())},
            "scope":"Exact finite archived block contrasts; distinct seed identities do not prove independence, equilibrium, mixing, continuous-mass sign, or physical confidence."}

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("archive",nargs="+",type=Path);p.add_argument("--first-step",required=True,type=int)
    p.add_argument("--last-step",required=True,type=int);a=p.parse_args()
    try:
        print(dump(summarize(*load(a.archive),a.first_step,a.last_step)))
    except (ValueError,TypeError,AttributeError,KeyError,ZeroDivisionError,OverflowError,OSError) as e:
        p.error(str(e))

if __name__=="__main__":main()

