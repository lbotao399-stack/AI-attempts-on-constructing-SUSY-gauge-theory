import gzip,hashlib,itertools,json,sys,zlib
from decimal import Decimal
from fractions import Fraction as F
from pathlib import Path
def evalbox(box):
    vs=[]
    for c,d,t,u,s,v in itertools.product(*box):
        vs.append((t,c*u-d*t,t*v-u*s))
    I=[(min(row),max(row)) for row in zip(*vs)]
    q=[n/d for _,d,n in vs] if I[1][0]*I[1][1]>0 else None
    return I, (min(q),max(q)) if q else None
def scale(box, C,T,S): return [(lo/a,hi/a) for (lo,hi),a in zip(box,(C,C,T,T,S,S))]
def compare(box, factors):
    orig,ratio=evalbox(box)
    C,T,S=factors
    new,nratio=evalbox(scale(box,*factors))
    assert [(a*k,b*k) for (a,b),k in zip(new,(T,C*T,T*S))]==orig
    assert (nratio is None)==(ratio is None)
    if ratio is not None: assert tuple(x*S/C for x in nratio)==ratio
    return orig,ratio
def analyze(path):
    raw=gzip.decompress(Path(path).read_bytes())
    digest=hashlib.sha256(raw).hexdigest()
    assert digest=="1a206b7050da79d3410791aa82dc4e93304eead3d65b5663985f7a03c8303ff6"
    rows={}
    for line in raw.splitlines():
        body,crc=line.rsplit(b" ",1)
        assert zlib.crc32(body)==int(crc)
        row=json.loads(body,parse_float=Decimal)
        rows.setdefault(row["seed"],{})[row["step"]]=row
    result={}
    for seed in (819000,819002):
        a,b=rows[seed],rows[seed+1]
        for i,mass in enumerate(a[0]["masses"]):
            def means(archive):
                return [sum(F(archive[it]["signed_channels"][i][2][sink][proj]) for it in range(148,295))/147 for sink in range(3) for proj in range(2)]
            one,two=means(a),means(b)
            width=max(abs(x-y) for x,y in zip(one,two))/2
            box=[(max(-1,max(x,y)-width),min(1,min(x,y)+width)) for x,y in zip(one,two)]
            assert all(a<=b for a,b in box)
            I,R=compare(box,(F(1,8),F(1,4),F(1,2)))
            result[mass]={"positive_or_negative":[1 if a>0 else -1 if b<0 else 0 for a,b in I],"exact_ranges":[[str(a),str(b)] for a,b in I],"ratio":None if R is None else [str(a) for a in R]}
    return result
if __name__=="__main__":
    # D<0 two terms, shared T; protect ray cancellation and ratio identity.
    good=[(F(1),F(2)),(F(2),F(3)),(F(1),F(2)),(F(-2),F(-1)),(F(2),F(4)),(F(1),F(3))]
    I,R=compare(good,(F(1,7),F(2,3),F(5,3)))
    assert I[1][1]<0 and I[2][0]>0 and R is not None and R[1]<0
    bad=[(F(x),F(x)) for x in (1,2,3,6,1,3)]
    I,R=compare(bad,(F(1,7),F(2,3),F(5,3)))
    assert I[1]==(0,0) and I[2]==(3,3) and R is None
    print(json.dumps(analyze(sys.argv[1]),indent=2))

