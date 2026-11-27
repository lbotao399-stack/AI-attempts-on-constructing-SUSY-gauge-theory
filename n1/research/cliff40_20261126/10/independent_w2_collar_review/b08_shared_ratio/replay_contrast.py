from fractions import Fraction as F
from decimal import Decimal
import gzip,hashlib,itertools,json,sys,zlib
from pathlib import Path
from collections import Counter

def sgn(x): return (x>0)-(x<0)
def wedge(a,b): return a[0]*b[1]-a[1]*b[0]
def metrics(left,right):
    c,_,s=left
    _,t,_=right
    return wedge(c,t),wedge(t,s)
def blend(e,m,x):
    return [[a+x*b for a,b in zip(ee,mm)] for ee,mm in zip(e,m)]
def validate(path):
    raw=gzip.decompress(Path(path).read_bytes())
    digest=hashlib.sha256(raw).hexdigest()
    assert digest=="1a206b7050da79d3410791aa82dc4e93304eead3d65b5663985f7a03c8303ff6"
    rows={}
    for line in raw.splitlines():
        data,crc=line.rsplit(b" ",1)
        assert zlib.crc32(data)==int(crc)
        r=json.loads(data,parse_float=Decimal)
        if r["seed"] in rows and not r["accepted"]: assert r["signed_channels"]==rows[r["seed"]][r["step"]-1]["signed_channels"]
        assert r["step"] not in rows.setdefault(r["seed"],{})
        rows[r["seed"]][r["step"]]=r
    assert set(rows)==set(range(819000,819004))
    assert min(max(g) for g in rows.values())==294
    return rows,digest
def means(group,m,p,a,b):
    return [[sum(F(group[k]["signed_channels"][m][p][j][s]) for k in range(a,b+1))/(b-a+1) for s in range(2)] for j in range(3)]
def summary(left,right):
    h,c=left,right
    corners=[metrics(x,y) for x,y in itertools.product((h,c),repeat=2)]
    cross=[F(a+b)/2 for a,b in zip(corners[1],corners[2])]
    bounds=[(min(x),max(x)) for x in zip(*corners)]
    # Linear-fractional by each of the two nuisance weights when D is protected.
    ratio=[F(b)/a for a,b in corners] if bounds[0][0]*bounds[0][1]>0 else []
    return dict(cross=list(map(str,cross)),cross_sign=list(map(sgn,cross)),rectangle_bounds=[[str(a),str(b)] for a,b in bounds],robust_sign=[sgn(a) if a*b>0 else 0 for a,b in bounds],ratio=[str(min(ratio)),str(max(ratio))] if ratio else None)
def replay(path):
    raw,sha=validate(path)
    out=[]
    for a,b in [(1,147),(148,294)]:
        for seed in (819000,819002):
            for i,m in enumerate(raw[seed][0]["masses"]):
                mat=[[means(raw[s],i,p,a,b) for p in range(3)] for s in (seed,seed+1)]
                orig=summary(*(v[2] for v in mat))
                cand={str(l):summary(*(blend(v[0],v[1],l) for v in mat)) for l in map(F,(0,1,2,-1))}
                # The archived full channels are separately rounded; this quantifies rather than assumes equality.
                mismatch=max(abs(x-y) for v in mat for r,s in zip(v[2],blend(v[0],v[1],F(1))) for x,y in zip(r,s))
                out.append(dict(window=[a,b],mass=m,seeds=[seed,seed+1],native_full=orig,changed_mark_candidates=cand,max_exact_mean_full_rounding_gap=str(mismatch)))
    return dict(raw_sha256=sha,blocks=out)
if __name__=="__main__":
    h=[[1,0],[0,1],[1,1]]
    c=[[0,1],[1,0],[1,0]]
    s=summary(h,c)
    assert s['cross_sign'][0]==0 and s['robust_sign'][0]==0 and s['ratio'] is None
    s=summary(h,h)
    assert s['cross_sign']==s['robust_sign']==[1,-1] and s['ratio']==['-1','-1']
    print(json.dumps(replay(sys.argv[1]),indent=2))

