import argparse, collections, hashlib, io, json, math
from fractions import Fraction as F
from pathlib import Path

import numpy as np


def read_pinned(path, digest):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != digest:
        raise ValueError(f"{path}: SHA-256 mismatch")
    return raw


def mul(a, b):
    w,x,y,z=a; W,X,Y,Z=b
    return (w*W-x*X-y*Y-z*Z, w*X+x*W+y*Z-z*Y,
            w*Y-x*Z+y*W+z*X, w*Z+x*Y-y*X+z*W)


def cutoff(n):
    c=1-F(1,n)
    return 1-(4*c**3-3*c)**2


def main():
    ap=argparse.ArgumentParser(description="Read-only exact temporal sufficient gap cross-check")
    ap.add_argument("geometry",type=Path)
    ap.add_argument("field_700007_128",type=Path)
    ap.add_argument("field_700050_32",type=Path)
    a=ap.parse_args()
    raw=read_pinned(a.geometry,"4587858b948e0cce62fec8cb1c2c9b8a69d11d916b3b39aa87d0826580791dbb")
    rows=json.loads(raw)["rows"]
    geom={(s,t):q for s,t,q,_ in rows}
    assert len(geom)==len(rows)==1472
    counts=collections.Counter()
    totals=collections.Counter()
    for (s,_),h in geom.items():
        beta=4+4*((s//2)%2)
        totals[beta]+=1
        for n in (2592,5184):
            counts[beta,n]+=F(h)**2>cutoff(n)
    assert totals=={4:512,8:960}
    fields=[]
    for s,t,p,sha in [
        (700007,128,a.field_700007_128,"c4d8b8c17aa76b75e5d78edfafe9bf979312687e1afd8f3c6da91398338d4be1"),
        (700050,32,a.field_700050_32,"ef387bd00900139ccebe98e3a14e1ce412ac83839898abe0a64d32ebfaf131ac"),
    ]:
        u=np.load(io.BytesIO(read_pinned(p,sha)),allow_pickle=False)
        assert u.shape==(1296,4,4) and u.dtype.kind=="f" and u.dtype.itemsize==8
        hs=[]
        for x in range(216):
            h=(F(1),F(0),F(0),F(0))
            for _ in range(6):
                h=mul(h,tuple(F(float(q)) for q in u[x,0]))
                x=(x+216)%1296
            hs.append(h[0]**2/sum(z*z for z in h))
        h=min(hs)
        assert h>cutoff(2592) and abs(math.sqrt(float(h))-geom[s,t])<1e-12
        fields.append(dict(seed=s,step=t,file=p.name,min_squared_exact=str(h),
                           min_scalar=math.sqrt(float(h)),file_sha256=sha))
    print(json.dumps(dict(
        scope="Strict sufficient temporal test; exact on saved normalized dyadics only",
        threshold_squared={str(n):str(cutoff(n)) for n in (2592,5184)},
        geometry_denominators=totals,
        geometry_strict_pass_counts={str(k):v for k,v in counts.items()},
        exact_saved_fields=fields,
    ),indent=2))


if __name__=="__main__":
    main()
