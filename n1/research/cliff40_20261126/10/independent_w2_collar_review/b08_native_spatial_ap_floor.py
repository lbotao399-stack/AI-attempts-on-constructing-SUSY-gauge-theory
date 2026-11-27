import hashlib, json, math, struct, sys
from fractions import Fraction as F
from pathlib import Path

def qmul(a,b):
    w,x,y,z=a; W,X,Y,Z=b
    return (w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,
            w*Y-x*Z+y*W+z*X,w*Z+x*Y-y*X+z*W)

def neighbors(i):
    x,y,z=(i//36,(i//6)%6,i%6)
    return ((x-1)%6*36+y*6+z,(x+1)%6*36+y*6+z,
            x*36+(y-1)%6*6+z,x*36+(y+1)%6*6+z,
            x*36+y*6+(z-1)%6,x*36+y*6+(z+1)%6)

def main():
    b=Path(sys.argv[1]).read_bytes()
    assert len(b)==165888
    assert hashlib.sha256(b).hexdigest()=="b8c339e42c0087d88a859932f07a51ea9bd1dbbe42e4a2cae953893109d77733"
    den=2**32
    v=[]
    for i in range(216):
        a=(F(1),F(0),F(0),F(0))
        for t in range(6):
            a=qmul(a,tuple(map(F,struct.unpack_from("<4d",b,(i+216*t)*128))))
        k=a[0]**2/sum(x*x for x in a)
        # (asin(sqrt(k))/3)^2 >= exact, monotone Taylor lower
        u=k*(1+k/6)**2/9
        v.append(F(math.floor(den*(u/2-u*u/24)),den))
    nbs=[neighbors(i) for i in range(216)]
    if len(sys.argv)==3:
        h=json.loads(Path(sys.argv[2]).read_text())["witness_positive"]
        assert len(h)==216 and all(type(t) is int for t in h)
    else:
        # Float iteration proposes, but none of this certifies the bound.
        z=[1.0]*216
        for _ in range(128):
            z=[(4-float(v[i]))*z[i]+sum(z[j] for j in nbr)/2 for i,nbr in enumerate(nbs)]
            scale=max(z); z=[t/scale for t in z]
        h=[round(2**32*x) for x in z]
    assert min(h)>0
    ratios=[3+v[i]-F(sum(h[j] for j in nbr),2*h[i]) for i,nbr in enumerate(nbs)]
    lower=min(ratios)
    m=F(math.floor(lower*100000),100000)
    assert lower>m>=F(3,200)
    print(json.dumps({"lower":str(lower),"lower_float":float(lower),"mass":str(-m),
                      "margin":str(lower-m),"witness_positive":h,
                      "minimum_index":ratios.index(lower)},indent=2))

if __name__=="__main__":
    main()
