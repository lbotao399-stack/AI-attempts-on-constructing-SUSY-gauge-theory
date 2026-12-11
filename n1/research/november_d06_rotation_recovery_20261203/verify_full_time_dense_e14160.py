#!/usr/bin/env python3
"""Exact signed finite difference, joint phase and same-law subcolor check."""
import itertools
import sys
from fractions import Fraction as F
from hashlib import sha1
from pathlib import Path

def blob(path):
    data=path.read_bytes()
    return sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()

def main():
    d=Path(sys.argv[1])
    pins = {
        "diffusive_dense_predictor155.md": "b9a229056e6a16ea2ce3fe9eba1a2b3dc65ed841",
        "relative_dense_heat157.md": "c20b65dc98efb3ad37268d173e7770dd4aedcece",
        "transported_heat_ward158.md": "3999db9b06897ba1766b2f9f4e16ce38a6bc39f0",
        "affine_e14_score159.md": "462b4711270059d7808c88b347427b1d3e8f439e",
        "scalar_heat_jets159.md": "b9bbf28ee297c959e37452e71c1ce3c56720d662",
        "selector_ward159.md": "85100fe317ab4ef948bba5b2b429d0692c968a26"
    }
    for name,pin in pins.items():
        if pin is not None:
            assert blob(d/name)==pin,name
    weights=[F(-11,6),F(3),F(-3,2),F(1,3)]
    assert [sum((weights[j]*j**m for j in range(4)),F(0)) for m in range(4)]==[0,1,0,0]
    phases=0
    for modulus in range(3,12):
        for p,k,x,h,u in itertools.product(range(modulus),range(modulus),range(2),range(-2,3),range(-3,4)):
            direct=2*(-(p+k)*x+p*(x+h)+k*(x+u))
            central=(2*p+k)*h+k*(2*u-h)
            assert direct%(2*modulus)==central%(2*modulus)
            phases+=1
    # One positive four-configuration coupled fiber; P_inner updates one coordinate
    # at a time, U approximates the genuine whole-fiber conditional P exactly on constants.
    states=tuple(itertools.product(range(2),repeat=2))
    weights=[F(3),F(1),F(2),F(5)]
    total=sum(weights)
    pi=[x/total for x in weights]
    def inner_update(v,same):
        out=[]
        for x in states:
            inds=[j for j,y in enumerate(states) if y[same]==x[same]]
            out.append(sum(weights[j]*v[j] for j in inds)/sum(weights[j] for j in inds))
        return out
    def inner_scan(v):
        return [(x+y)/2 for x,y in zip(inner_update(v,0),inner_update(v,1))]
    eigchecks=0
    for a,b,c,digit in itertools.product(range(-3,4),repeat=4):
        f=list(map(F,(a,b,c,digit)))
        g=inner_scan(f)
        gf=inner_scan(g)
        avg=lambda v:sum(p*x for p,x in zip(pi,v))
        l2=lambda v:sum(p*x*x for p,x in zip(pi,v))
        var=avg(f)
        centered=[v-var for v in f]
        h=[v-var for v in g]
        assert avg(gf)==var==avg(g)
        # A conservative exact finite contraction on the centered fiber.
        assert l2(h) <= F(99,100)*l2(centered)
        eigchecks+=1
    tau=F(41,30); ell=F(7,10)
    assert ell>tau/2
    raw=-F(12,5)+4*(1-ell+F(1,5))+(2-ell)
    assert raw==F(9,10) and raw-tau/2==F(13,60)
    comp=-F(12,5)+2*(F(4,5))+2*(1-ell+F(1,5))+(2-ell)-tau/2
    assert comp==F(49,60) and comp-F(43,100)==F(29,75)
    assert F(4)+F(22,15)/2-F(547,32)<-12
    print(f"PASS {len(pins)} input pins; {phases} exact joint phases; {eigchecks} exact conditional-scan contractions; full R157 time/physical budgets")
if __name__=="__main__":
    main()
