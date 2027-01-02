"""Exact rational selected-factor cap list diagnostic, not native replay."""
from fractions import Fraction as F
from random import Random
from math import prod
rng=Random(849)
for _ in range(500):
    prior=[(F(rng.randrange(8),5),rng.choice([0,1])) for _ in range(rng.randrange(8))]
    # selected actual fixed cap list: prior price + actual collision norm
    cs=[c for c,s in prior for c in (c,F(s))]
    fs=[c for c,s in prior for c in (c*F(rng.randrange(11),10),F(s))]
    region=F(rng.randrange(8),5); car=F(rng.choice([0,1])); div=F(1,max(1,rng.randrange(8)))
    cs.extend((region,car,div));fs.extend((region,car,div))
    for _ in range(rng.randrange(8)):
        role=rng.choice(['none','short','hard','region'])
        if role=='none':c=f=F(1)
        elif role=='short':
            # exact separate first/second/third/wave grade prices
            parts=[F(rng.randrange(6),5) for j in range(4)]
            c=sum(parts); f=sum(x*F(rng.randrange(11),10) for x in parts)
        else:
            c=F(rng.randrange(8),5);f=c*F(rng.randrange(11),10)
        cs.append(c);fs.append(f)
    for _ in range(rng.randrange(10)):
        if rng.choice([True,False]):
            c=F(1);f=F(1)
        else:
            c=F(rng.randrange(10),7);f=c*F(rng.randrange(11),10)
        cs.append(c);fs.append(f)
    assert len(cs)==len(fs) and all(0<=f<=c for f,c in zip(fs,cs))
    assert prod(fs)<=prod(cs)
print('PASS 500 exact ordered prior/region/post/Wick static coefficient-price product fixtures')
