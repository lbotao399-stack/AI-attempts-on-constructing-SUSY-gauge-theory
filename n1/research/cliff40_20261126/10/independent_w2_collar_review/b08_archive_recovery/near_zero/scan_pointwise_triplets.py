"""Exact arithmetic on stored decimal ordinates, no measure inference."""
import collections,gzip,hashlib,json,zlib
from fractions import Fraction as F
from pathlib import Path
a=Path('ward-a8-first.rows.gz').read_bytes()
assert hashlib.sha256(a).hexdigest()=='d9eabbd0014c470155659e30e36ffc57965a48836cda7ce9549795441a8ae806'
sign=lambda a:1 if a>0 else -1 if a<0 else 0
summary=collections.defaultdict(collections.Counter)
for line in gzip.decompress(a).splitlines():
    s,c=line.rsplit(b" ",1);assert zlib.crc32(s)==int(c)
    r=json.loads(s,parse_float=F)
    if r["kind"]!="batch":continue
    obs=[r["endpoints"][0],r["base"],r["endpoints"][1]]
    pairs=[]
    for e in obs:
        q,t,v=e["channels"][2]
        D=q[0]*t[1]-q[1]*t[0];N=v[1]*t[0]-v[0]*t[1]
        pairs.append((sign(D),sign(N)))
        assert e["sign"]==1
    assert len(set(pairs))==1
    summary[r["beta"]][pairs[0]]+=1
assert list(map(sum,[summary[4].values(),summary[8].values()]))==[856,802]
# Mixed-sign fields: averaging marks is nonlinear, so pointwise zero flips
# is not a logical exclusion of a zero of the determinant of mean marks.
T1=(1,0);T2=(0,1);S1=(0,1)
N=lambda t,s: t[0]*s[1]-t[1]*s[0] # sign choice immaterial to the countercontrol.
summary_ex={}
for x in (F(1,2),F(2)):
    S2=(x,0)
    mt=tuple((a+b)/F(2) for a,b in zip(T1,T2))
    ms=tuple((a+b)/F(2) for a,b in zip(S1,S2))
    assert N(T1,S1)>0>N(T2,S2)
    summary_ex[str(x)]=str(N(mt,ms))
assert F(summary_ex['1/2'])>0>F(summary_ex['2'])
out={"scope":"pointwise archived decimal signs only; no mean determinant sign, no weights/ensemble confidence",
     "groups":[dict(beta=b,stable_sign_pairs=[dict(D=k[0],N=k[1],count=v) for k,v in sorted(x.items())]) for b,x in sorted(summary.items())],
     "averaged_marks_counterexample":summary_ex}
print(json.dumps(out,indent=2))
