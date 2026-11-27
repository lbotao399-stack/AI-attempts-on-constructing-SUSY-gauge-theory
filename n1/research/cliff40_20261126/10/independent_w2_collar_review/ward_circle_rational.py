"""Exact rational interpolation interface for one weighted Ward circle channel."""
import argparse,json
from fractions import Fraction as F
from pathlib import Path

def circle(t):
    q=1+t*t
    return (1-t*t)/q, 2*t/q

def recover(rows,d):
    """Return ascending coefficients of (1+t^2)^d F(circle(t))."""
    if len(rows)!=2*d+1: raise ValueError("wrong number of exact evaluations")
    if any(type(t) is not str or type(v) is not str for t,v in rows):
        raise ValueError("supply exact rational strings, not numerical solver output")
    nodes=[F(t) for t,v in rows]
    if len(set(nodes))!=len(nodes): raise ValueError("duplicate interpolation node")
    vals=[F(v)*(1+t*t)**d for t,(_,v) in zip(nodes,rows)]
    # In-place divided differences, then convert from Newton to monomial form.
    for order in range(1,len(rows)):
        for i in range(len(rows)-1,order-1,-1):
            vals[i]=(vals[i]-vals[i-1])/(nodes[i]-nodes[i-order])
    poly=[vals[-1]]
    for j in reversed(range(len(nodes)-1)):
        poly=[vals[j]-nodes[j]*poly[0]]+[poly[i-1]-nodes[j]*poly[i] for i in range(1,len(poly))]+[poly[-1]]
    return poly

def evaluate(poly,t,d):
    s=F(0)
    for a in reversed(poly):s=a+t*s
    return s/(1+t*t)**d

if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("samples",nargs="?",type=Path);ap.add_argument("--degree",type=int,default=18)
    args=ap.parse_args()
    if args.samples is None:
        d=18
        def f(t):
            x,y=circle(t)
            return 3*x**11*y**7 - y**17/5 + x/7
        t=[F(i,19) for i in range(-18,19)]
        p=recover([(str(i),str(f(i))) for i in t],d)
        assert len(p)==37 and p[-1]!=0
        assert all(evaluate(p,w,d)==f(w) for w in (F(2,3),F(-5,2),F(47,31)))
        try:recover([(0,0)]*37,d)
        except ValueError: pass
        else: raise AssertionError("float/int data must not silently enter exact fitting")
        print("Exact degree-18 adapter passed 3 rational holdouts and input-type rejection; no physical sample provided.")
    else:
        out=recover(json.loads(args.samples.read_text())["exact_samples"],args.degree)
        print(json.dumps(dict(degree=args.degree,numerator=[str(v) for v in out],denominator="(1+t^2)^degree")))
