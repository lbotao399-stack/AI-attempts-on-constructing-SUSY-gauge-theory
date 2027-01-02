"""Exact finite exterior rank-split diagnostic, including abstract Wick scalar."""
from fractions import Fraction as Q
from random import Random
R=Random(2527)
def add(x,y):
    z=x.copy()
    for k,v in y.items(): z[k]=z.get(k,Q(0))+v
    return {k:v for k,v in z.items() if v}
def scale(a,x): return {k:a*v for k,v in x.items() if a*v}
def wedge(x,y):
    z={}
    for i,a in x.items():
        for j,b in y.items():
            if i==j: continue
            k=tuple(sorted((i,j)))
            z[k]=z.get(k,Q(0))+a*b*(1 if i<j else -1)
    return {k:v for k,v in z.items() if v}
for ns in range(1,6):
    D=[(b,i) for b in (False,True) for i in range(ns)]
    for _ in range(30):
        # Arbitrary exterior ordered coefficients and physical output arms.
        K={(a,b):Q(R.randrange(-20,21)) for a in D for b in D if a<b}
        arms={a:{i:Q(R.randrange(-7,8)) for i in range(5)} for a in D}
        contacts={(a,b):Q(R.randrange(-7,8)) if a[0]!=b[0] else Q(0)
                  for a in D for b in D if a<b}
        def read(a,b):
            if a==b:return Q(0)
            return K[a,b] if a<b else -K[b,a]
        def issue(a,b):
            if a==b:return {}
            H=wedge(arms[a],arms[b])
            C=contacts[a,b] if a<b else -contacts[b,a]
            if C:H[()]=C
            return H
        original={}
        for (a,b),v in K.items():original=add(original,scale(v,issue(a,b)))
        mixed={}; charged={}
        for a in D:
            for b in D:
                if a[0] and not b[0]:
                    mixed=add(mixed,scale(read(a,b),issue(a,b)))
                elif a[0]==b[0]:
                    charged=add(charged,scale(read(a,b)/2,issue(a,b)))
        assert () not in charged
        assert original==add(mixed,charged)
print('PASS: 150 exact finite full-degree2 ordered/mixed/same-tag splits, including zero charged Wick scalar')
